module
public import P.FrameIndexWeight_M53790
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem period_degree_one_2 : period_degree_condition 0 (1 : polynomial_index_space_1 g) := by
  simpa using constant_has_degree_zero (g := g) 1

private theorem relative_degree_bound_zero_1 (d : ℕ) : relative_degree_bound_2 d (0 : relative_polynomial g) :=
  ⟨0, 0, 1, one_ne_zero, period_degree_zero _, period_degree_one_2, by rw [zero_mul, map_zero]⟩

private theorem relative_degree_finset_sum {ι : Type*} (t : Finset ι) {d : ℕ} {x : ι → relative_polynomial g}
    (hx : ∀ i ∈ t, relative_degree_bound_2 d (x i)) : relative_degree_bound_2 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact relative_degree_bound_zero_1 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private def relative_polynomial_subring (g : ℕ) : Subring (Polynomial (relative_polynomial g)) where
  carrier := {P | ∀ n, relative_degree_bound_2 n (P.coeff n)}
  mul_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_mul]
    refine relative_degree_finset_sum _ fun p hp => ?_
    have h := (hP p.1).mul (hQ p.2)
    rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at h
  one_mem' n := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h
      have h1 := relative_degree_algebra_map (g := g) period_degree_one_2
      rwa [map_one] at h1
    · exact relative_degree_bound_zero_1 n
  add_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_add]
    exact (hP n).add (hQ n)
  zero_mem' n := by
    rw [Polynomial.coeff_zero]
    exact relative_degree_bound_zero_1 n
  neg_mem' {P} hP n := by
    rw [Polynomial.coeff_neg]
    have h := (hP n).period_degree_nat_mul (-1)
    rwa [Int.cast_neg, Int.cast_one, neg_one_mul] at h

private theorem mem_relative_polynomials_iff {P : Polynomial (relative_polynomial g)} :
    P ∈ relative_polynomial_subring g ↔ ∀ n, relative_degree_bound_2 n (P.coeff n) :=
  ⟨fun h => h, fun h => h⟩

private theorem monomial_mem_relative_polynomials {k : ℕ} {c : relative_polynomial g} (hc : relative_degree_bound_2 k c) :
    Polynomial.C c * Polynomial.X ^ k ∈ relative_polynomial_subring g := mem_relative_polynomials_iff.mpr fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact hc
  · exact relative_degree_bound_zero_1 n

private theorem aeval_mem_relative_polynomials {σ : Type*} {f : σ → Polynomial (relative_polynomial g)}
    (hf : ∀ i, f i ∈ relative_polynomial_subring g) (p : MvPolynomial σ ℤ) : aeval f p ∈ relative_polynomial_subring g := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (hf i)

private theorem eq_zero_of_eval_one_eq_zero {P : Polynomial (relative_polynomial g)}
    (hP : P ∈ relative_polynomial_subring g) (h : P.eval 1 = 0) : P = 0 := by
  rw [Polynomial.eval_eq_sum_range] at h
  simp only [one_pow, mul_one] at h
  have hz := relative_degree_bound_2.integral_relation_of_relatively_closed (fun d _ => mem_relative_polynomials_iff.mp hP d) h
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < P.natDegree + 1
  · exact hz n (Finset.mem_range.mpr hn)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem aev_103 {σ K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (p : MvPolynomial σ ℤ) : aeval (fun i => f (v i)) p = f (aeval v p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

private theorem aeval_scale_variables {σ K : Type*} [CommRing K] (c : σ → ℤ) (v : σ → K) (p : MvPolynomial σ ℤ) :
    aeval v (aeval (fun i => C (c i) * X i) p) = aeval (fun i => (c i : K) * v i) p := by
  rw [show aeval (fun i => C (c i) * X i) p = bind₁ (fun i => C (c i) * X i) p from rfl, aeval_bind₁]
  refine congrArg (fun f => aeval f p) (funext fun i => ?_)
  simp

private theorem nat_degree_aeval_mul_x_le {σ R : Type*} [CommRing R] {f : σ → Polynomial R} {K : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ K) (p : MvPolynomial σ ℤ) : (aeval f p).natDegree ≤ p.totalDegree * K := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast, Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).natDegree ≤ ∑ i ∈ m.support, m i * K :=
        Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hf i))
    _ = (m.sum fun _ e => e) * K := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * K := Nat.mul_le_mul_right _ (le_totalDegree hm)

private theorem relative_degree_bound_frame_polynomial
    (o : Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M))) :
    relative_degree_bound_2 (frame_index_weight_1 g M o) (relative_polynomial_of_index g M o) := by
  rcases o with _ | a | f | E
  · exact relative_degree_algebra_map (constant_has_degree_zero _)
  · exact relative_degree_algebra_map (theta_constant_period_degree M a)
  · exact relative_degree_algebra_map (frame_index_degree_1 M f)
  · exact relative_degree_algebra_map (period_degree_of_rank_index_polynomial M E)

private theorem mv_polynomial_bounded_mono {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded_1 a P) :
    Bounded_1 b P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a b P 0).1 h hP

private theorem bounded_X {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_integer_constant {σ : Type} {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : Bounded_1 a (C m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a a 0 0).2.2.2.1 m h

private theorem bounded_mul_of_bounded_factors {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (hQ : Bounded_1 b Q) :
    Bounded_1 (a + b) (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_aeval_2 {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded_1 b (f i)) : Bounded_1 (a + a * b) (aeval f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ a b P 0).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem bounded_finset_sum_5 {σ ι : Type} {a : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, Bounded_1 a (f i)) : Bounded_1 (a + t.card) (∑ i ∈ t, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {z : K} {a b : ℕ} (h : Alg_102 a y z)
    (hab : a ≤ b) : Alg_102 b y z := by
  obtain ⟨H, hH, h_loc_24104, h_loc_9833⟩ := h
  exact ⟨H, hH, mv_polynomial_bounded_mono hab h_loc_24104, h_loc_9833⟩

private theorem degree_expression_le_self_pow (L : ℕ) (hL : 7 ≤ L) :
    L + L * ((L * L + 1 + L * L) * L + 1) ≤ (L + 2) ^ (L + 2) ∧
      (L * L + 1) * (L * L + 1) + (L * L + 1 + L * L) * (L * L + 1) * (L * L + 1) + 1 + (L * L + 1) ≤
        (L + 2) ^ (L + 2) := by
  have h7 : (L + 2) ^ 7 ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 7 := ⟨L - 7, by omega⟩
  constructor <;> refine le_trans ?_ h7 <;> ring_nf <;> nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
    Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6), Nat.zero_le (k ^ 7)]

theorem algebraic_size_of_level_subfield {G : ℕ → ℕ} (hS : CommonModulusApproximation_1 G) (hG : Num_100 G) (E : FinitelyIndexedField) (ψ : relative_polynomial g →+* E.K) {s : ℕ}
    (hs : g + M ≤ s) (hw : E.Inv_100 s fun o => ψ (relative_polynomial_of_index g M o)) {x : relative_polynomial g}
    (hx : x ∈ level_subfield g M) (hxs : Alg_102 s E.y (ψ x)) {D : ℕ} {xs : ℕ → relative_polynomial g}
    (hxd : ∀ d, relative_degree_bound_2 d (xs d) ∧ xs d ∈ level_subfield g M) (hsum : x = ∑ d ∈ Finset.range D, xs d) :
    (∀ d < D, G^[4] s ≤ d → xs d = 0) ∧ ∀ d < D, Alg_102 (G^[4] s) E.y (ψ (xs d)) := by
  classical
  obtain ⟨⟨-, h_loc_22492, -, -, har_101, -⟩, -⟩ := hS
  have hs1 : 1 ≤ s := by
    have h := hw.2.1
    rw [Fintype.card_option] at h
    omega
  set L := G s with hL
  have h_le_610 : (s + 2) ^ (s + 2) ≤ L := hG.2 s
  have h_loc_8971 : 27 ≤ L := by
    have h3 : 27 ≤ (s + 2) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (s + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact h3.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans h_le_610)
  have differential_eq : (L + 2) ^ (L + 2) ≤ G^[2] s := hG.2 L
  have h_lt_713 : G^[2] s < G^[3] s := Num_100.weight_lt_of_boundary_bound hG (G^[2] s)
  have h_lt_422 : G^[3] s < G^[4] s := Num_100.weight_lt_of_boundary_bound hG (G^[3] s)
  have h_le_2234 : L * L ≤ (L + 2) ^ (L + 2) := by
    calc L * L ≤ (L + 2) ^ 2 := by nlinarith
      _ ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsL : s ≤ G^[2] s := (Num_100.weight_lt_of_boundary_bound hG s).le.trans ((Nat.le_mul_self L).trans (h_le_2234.trans differential_eq))
  set m0 := L * L with hm0
  have hK : matrix_size_bound_3 g + g + 2 ≤ L := by
    have hgs : g ≤ s := by omega
    have h1 : g * (g + 1) / 2 ≤ s * (s + 1) := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hgs (by omega))
    have h2 : s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ (s + 2) := by
      calc s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ 3 := by ring_nf; nlinarith
        _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold matrix_size_bound_3
    generalize g * (g + 1) / 2 = q at h1 ⊢
    generalize s * (s + 1) = r at h1 h2
    generalize (s + 2) ^ (s + 2) = e at h2 h_le_610
    omega
  have hwt : ∀ o, frame_index_weight_1 g M o ≤ L := by
    rintro (_ | _ | _ | _) <;> simp only [frame_index_weight_1, Option.elim, Sum.elim] <;> omega
  set w := relative_polynomial_of_index g M with h_arg_482
  set W : Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M)) → E.K := fun o => ψ (w o)
    with h_arg_5154
  have h_mem_11 : ψ x ∈ gen W := by
    have hle : level_subfield g M ≤ (gen W).toSubfield.comap ψ :=
      Subfield.closure_le.mpr (by
        rintro _ ⟨o, rfl⟩
        exact Subfield.mem_comap.mpr (IntermediateField.subset_adjoin ℚ (Set.range W) ⟨o, rfl⟩))
    exact hle hx
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := har_101 E s _ W (ψ x) hw hxs h_mem_11
  have hW : ∀ p : MvPolynomial _ ℤ, aeval W p = ψ (aeval w p) := fun p => aev_103 ψ w p
  have h_loc_513 : aeval w b ≠ 0 := fun h => analytic_polynomial_condition_of_special_linear (by rw [hW, h, map_zero])
  have hab' : aeval w b * x = aeval w a := ψ.injective (by rw [map_mul, ← hW, ← hW, hab])
  set lift : Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M)) → Polynomial (relative_polynomial g) :=
    fun o => Polynomial.C (w o) * Polynomial.X ^ frame_index_weight_1 g M o with h_arg_11317
  have hlift : ∀ o, lift o ∈ relative_polynomial_subring g := fun o =>
    monomial_mem_relative_polynomials (relative_degree_bound_frame_polynomial o)
  have h_loc_6976 : ∀ (t : relative_polynomial g) (p : MvPolynomial _ ℤ),
      (aeval lift p).eval t = aeval (fun o => w o * t ^ frame_index_weight_1 g M o) p := by
    intro t p
    rw [← Polynomial.coe_evalRingHom]
    refine (aev_103 (Polynomial.evalRingHom t) lift p).symm.trans ?_
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [h_arg_11317]
  have h_loc_11621 : ∀ p : MvPolynomial _ ℤ, (aeval lift p).eval 1 = aeval w p := fun p => by
    rw [h_loc_6976]
    simp only [one_pow, mul_one]
  set base_point_free_map_condition : Polynomial (relative_polynomial g) := ∑ d ∈ Finset.range D, Polynomial.C (xs d) * Polynomial.X ^ d with h_arg_5994
  have h_le_8709 : base_point_free_map_condition ∈ relative_polynomial_subring g := sum_mem fun d _ => monomial_mem_relative_polynomials (hxd d).1
  have h_loc_17652 : base_point_free_map_condition.eval 1 = x := by simp [base_point_free_map_condition, hsum, Polynomial.eval_finsetSum]
  have height_bound_prod : base_point_free_map_condition * aeval lift b = aeval lift a := by
    have h0 := eq_zero_of_eval_one_eq_zero
      (sub_mem (mul_mem h_le_8709 (aeval_mem_relative_polynomials hlift b)) (aeval_mem_relative_polynomials hlift a))
      (by rw [Polynomial.eval_sub, Polynomial.eval_mul, h_loc_17652, h_loc_11621, h_loc_11621, mul_comm, hab', sub_self])
    exact sub_eq_zero.mp h0
  have h_le_471 : ∀ o, (lift o).natDegree ≤ L := fun o => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hwt o)
  have h_mem_1346 : (aeval lift a).natDegree ≤ m0 := (nat_degree_aeval_mul_x_le h_le_471 a).trans (Nat.mul_le_mul_right _ ha.1)
  have h_loc_8252 : (aeval lift b).natDegree ≤ m0 := (nat_degree_aeval_mul_x_le h_le_471 b).trans (Nat.mul_le_mul_right _ hb.1)
  have hB0 : aeval lift b ≠ 0 := fun h => h_loc_513 (by rw [← h_loc_11621, h, Polynomial.eval_zero])
  have h_le_8486 : base_point_free_map_condition.natDegree ≤ m0 := by
    by_cases hX : base_point_free_map_condition = 0
    · rw [hX, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have h := Polynomial.natDegree_mul hX hB0
      rw [height_bound_prod] at h
      omega
  have hcoeff : ∀ d < D, base_point_free_map_condition.coeff d = xs d := by
    intro d hd
    simp [base_point_free_map_condition, Polynomial.finsetSum_coeff, hd]
  have h_loc_13721 : ∀ d, m0 < d → base_point_free_map_condition.coeff d = 0 := fun d hd =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨fun d hd h_loc_19758 => by rw [← hcoeff d hd]; exact h_loc_13721 d (by omega), fun d hd => ?_⟩
  by_cases hdn : m0 < d
  · rw [← hcoeff d hd, h_loc_13721 d hdn, map_zero]
    refine ⟨X none, X_ne_zero _, mv_polynomial_bounded_mono (by omega) (bounded_X none), by simp⟩
  push Not at hdn
  have : CharZero (relative_polynomial g) := RingHom.charZero ψ
  set n := m0 + 1 with hn
  set T := m0 + 1 + m0 with hT
  set B := aeval lift b with hB
  set S := (Finset.range T).filter (fun t : ℕ => B.eval (t : relative_polynomial g) ≠ 0) with h_arg_6805
  have h_le_2444 : n ≤ S.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range T)
      (fun t : ℕ => B.eval (t : relative_polynomial g) ≠ 0)
    have h2 : ((Finset.range T).filter (fun t : ℕ => ¬ B.eval (t : relative_polynomial g) ≠ 0)).card ≤ m0 := by
      calc _ ≤ B.roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun t : ℕ => (t : relative_polynomial g))
              (fun t ht => by
                rw [Finset.mem_coe, Finset.mem_filter, not_not] at ht
                rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB0, Polynomial.IsRoot.def]
                exact ht.2)
              (fun t _ t' _ h => Nat.cast_injective h)
        _ ≤ Multiset.card B.roots := Multiset.toFinset_card_le _
        _ ≤ B.natDegree := Polynomial.card_roots' _
        _ ≤ m0 := h_loc_8252
    rw [Finset.card_range, ← h_arg_6805] at h1
    omega
  obtain ⟨S', h_subset_6, h_loc_5986⟩ := Finset.exists_subset_card_eq h_le_2444
  set residue_approximation_of_discrete_norm : Fin n → ℕ := fun i => S'.orderEmbOfFin h_loc_5986 i with polynomial_criterion_of_level_bounds
  have h_inj_76 : Function.Injective residue_approximation_of_discrete_norm := (S'.orderEmbOfFin h_loc_5986).injective
  have h_mem_1316 : ∀ i, residue_approximation_of_discrete_norm i ∈ S := fun i => h_subset_6 (Finset.orderEmbOfFin_mem S' h_loc_5986 i)
  have h_lt_1316 : ∀ i, residue_approximation_of_discrete_norm i < T := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (h_mem_1316 i)).1
  have h_loc_19526 : ∀ i, B.eval (residue_approximation_of_discrete_norm i : relative_polynomial g) ≠ 0 := fun i => (Finset.mem_filter.mp (h_mem_1316 i)).2
  have h_loc_17910 : ∀ (t : ℕ) (p : MvPolynomial _ ℤ),
      aeval W (aeval (fun o => C ((t : ℤ) ^ frame_index_weight_1 g M o) * X o) p) = ψ ((aeval lift p).eval (t : relative_polynomial g)) := by
    intro t p
    rw [aeval_scale_variables, h_loc_6976, ← aev_103]
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [h_arg_5154, mul_comm]
  have h_loc_13642 : ∀ t < T, ∀ o, ((t : ℤ) ^ frame_index_weight_1 g M o).natAbs ≤ 2 ^ (T * L) := by
    intro t ht o
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc t ^ frame_index_weight_1 g M o ≤ T ^ L :=
          (Nat.pow_le_pow_left ht.le _).trans (Nat.pow_le_pow_right (by omega) (hwt o))
      _ ≤ (2 ^ T) ^ L := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (T * L) := (pow_mul _ _ _).symm
  have h_lt_1068 : ∀ t < T, ∀ p : MvPolynomial _ ℤ, Bounded_1 L p →
      Bounded_1 (G^[2] s) (aeval (fun o => C ((t : ℤ) ^ frame_index_weight_1 g M o) * X o) p) := by
    intro t ht p hp
    have h1 := bounded_aeval_2 hp _ fun o => bounded_mul_of_bounded_factors (bounded_integer_constant (h_loc_13642 t ht o)) (bounded_X o)
    exact mv_polynomial_bounded_mono ((degree_expression_le_self_pow L (by omega)).1.trans differential_eq) h1
  have hxt : ∀ i, Alg_102 (G^[3] s) E.y (ψ (base_point_free_map_condition.eval (residue_approximation_of_discrete_norm i : relative_polynomial g))) := by
    intro i
    have hq : Quo_100 (G^[2] s) W (ψ (base_point_free_map_condition.eval (residue_approximation_of_discrete_norm i : relative_polynomial g))) := by
      refine ⟨_, _, h_lt_1068 _ (h_lt_1316 i) a ha, h_lt_1068 _ (h_lt_1316 i) b hb, ?_, ?_⟩
      · rw [h_loc_17910]
        exact (map_ne_zero ψ).mpr (h_loc_19526 i)
      · rw [h_loc_17910, h_loc_17910, ← map_mul, ← Polynomial.eval_mul, mul_comm, height_bound_prod]
    exact (h_loc_22492 E (G^[2] s) _).1 W _ (fun l => alg_111 (hw.2.2 l) hsL) hq
  set V : Matrix (Fin n) (Fin n) ℤ := Matrix.vandermonde fun i => (residue_approximation_of_discrete_norm i : ℤ) with hV
  have h_ne_zero_116 : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h => h_inj_76 (by exact_mod_cast h)
  have h_loc_576 : ∀ i k, |V i k| ≤ 2 ^ (T * n) := by
    intro i k
    rw [hV, Matrix.vandermonde_apply]
    have h : residue_approximation_of_discrete_norm i ^ (k : ℕ) ≤ 2 ^ (T * n) :=
      calc residue_approximation_of_discrete_norm i ^ (k : ℕ) ≤ T ^ n := (Nat.pow_le_pow_left (h_lt_1316 i).le _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
        _ ≤ (2 ^ T) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (T * n) := (pow_mul _ _ _).symm
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h
  have h_loc_6354 : ∀ A : Matrix (Fin n) (Fin n) ℤ, (∀ i k, |A i k| ≤ 2 ^ (T * n)) →
      A.det.natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro A hA
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hA
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at h
    have h' : A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := by exact_mod_cast h
    calc A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := h'
      _ ≤ (2 ^ n) ^ n * (2 ^ (T * n)) ^ n :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 ^ (n * n + T * n * n) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have h_le_6499 : ∀ j i, (V.adjugate j i).natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro j i
    rw [Matrix.adjugate_apply]
    refine h_loc_6354 _ fun i' k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · exact h_loc_576 _ _
  set h_loc_10377 : Matrix (Fin n) (Fin n) E.K := (Int.castRingHom E.K).mapMatrix V with hVK
  set commuting_span_involution_bound : Fin n → E.K := fun k => ψ (base_point_free_map_condition.coeff k) with h_le_1258
  set matrix_lattice_of_coprime_level : Fin n → E.K := fun i => ψ (base_point_free_map_condition.eval (residue_approximation_of_discrete_norm i : relative_polynomial g)) with h_arg_2293
  have h_loc_20082 : matrix_lattice_of_coprime_level = h_loc_10377.mulVec commuting_span_involution_bound := by
    funext i
    simp only [h_arg_2293, Matrix.mulVec, dotProduct, hVK, RingHom.mapMatrix_apply, Matrix.map_apply, hV,
      Matrix.vandermonde_apply, h_le_1258]
    rw [Polynomial.eval_eq_sum_range' (n := n) (by omega), map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hlo_102 : h_loc_10377.adjugate.mulVec matrix_lattice_of_coprime_level = h_loc_10377.det • commuting_span_involution_bound := by
    rw [h_loc_20082, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h_loc_17544 : h_loc_10377.adjugate = (Int.castRingHom E.K).mapMatrix V.adjugate := (RingHom.map_adjugate _ _).symm
  have h_loc_10199 : h_loc_10377.det = (V.det : E.K) := (RingHom.map_det _ _).symm
  set j : Fin n := ⟨d, by omega⟩ with hj
  have hq : Quo_100 (G^[3] s) matrix_lattice_of_coprime_level (ψ (xs d)) := by
    refine ⟨∑ i : Fin n, C (V.adjugate j i) * X i, C V.det, ?_, ?_, ?_, ?_⟩
    · have h := bounded_finset_sum_5 (a := n * n + T * n * n + 1) Finset.univ
        (fun i : Fin n => (C (V.adjugate j i) * X i : MvPolynomial (Fin n) ℤ))
        fun i _ => bounded_mul_of_bounded_factors (bounded_integer_constant (h_le_6499 j i)) (bounded_X i)
      refine mv_polynomial_bounded_mono ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact (degree_expression_le_self_pow L (by omega)).2.trans (differential_eq.trans h_lt_713.le)
    · refine mv_polynomial_bounded_mono ?_ (bounded_integer_constant (h_loc_6354 V h_loc_576))
      have := (degree_expression_le_self_pow L (by omega)).2
      exact ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ n)).trans (this.trans (differential_eq.trans h_lt_713.le))
    · rw [aeval_C, eq_intCast]
      exact Int.cast_ne_zero.mpr h_ne_zero_116
    · have h := congrFun hlo_102 j
      rw [h_loc_17544, h_loc_10199] at h
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul, h_le_1258, eq_intCast] at h
      rw [aeval_C, map_sum, eq_intCast, ← hcoeff d hd]
      simp only [map_mul, aeval_X, eq_intCast, map_intCast]
      have h_loc_2026 : (j : ℕ) = d := rfl
      rw [h_loc_2026] at h
      exact h.symm
  exact (h_loc_22492 E (G^[3] s) (Fin n)).1 matrix_lattice_of_coprime_level _ hxt hq

end w_arith.AbelianHeights_1.PolynomialRelations_11
