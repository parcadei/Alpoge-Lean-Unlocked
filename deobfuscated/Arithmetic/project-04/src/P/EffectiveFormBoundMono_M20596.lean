import P.ResidueBasisLifts_M39371
import P.Place_M37035
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField Module w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

section Algebra
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem derivation_height_eq_det_mul_prod_inv (D : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    derivation_height D u = exists_section_derivative_matrix D u * ∏ l, (u l)⁻¹ := by
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.transpose (Matrix.of fun i j => D j (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [derivation_height, exists_section_derivative_matrix, h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]

private theorem derivation_mv_polynomial_aeval (D : Derivation ℚ K K) (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) :
    D (aeval u p) = ∑ j, aeval u (pderiv j p) * D (u j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Finset.mul_sum, Pi.single_apply,
      mul_ite, mul_one, mul_zero, map_add, apply_ite (aeval u), map_zero, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [mul_assoc]

private theorem adjoin_root_elim_eq (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) : aeval u p ∈ gen u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

private theorem derivation_height_eq_ratio (hF : polynomial_expansion_condition_2) (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (i : Fin n)
    (r : MvPolynomial (Fin n) ℤ) (hu : derivation_height D u ≠ 0) (hq : aeval u (pderiv i r) ≠ 0) :
    u i ≠ 0 ∧ aeval u r ≠ 0 ∧
      derivation_height D u = aeval u r / (u i * aeval u (pderiv i r)) * derivation_height D (Function.update u i (aeval u r)) ∧
      derivation_height D (Function.update u i (aeval u r)) ≠ 0 := by
  classical
  set y := aeval u r with hy
  set q := aeval u (pderiv i r) with h_arg_1052
  have blo_104 := derivation_height_eq_det_mul_prod_inv D u
  have height_bound_prod : ∏ l, (u l)⁻¹ ≠ 0 := by rw [blo_104] at hu; exact right_ne_zero_of_mul hu
  have h_loc_2086 : exists_section_derivative_matrix D u ≠ 0 := by rw [blo_104] at hu; exact left_ne_zero_of_mul hu
  have hui : u i ≠ 0 := fun h => height_bound_prod (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))
  obtain ⟨-, D', hD', hmul⟩ := (hF K n D u).2 h_loc_2086
  have hlo_117 : D' i y = q := by
    rw [hy, derivation_mv_polynomial_aeval, Finset.sum_eq_single i]
    · rw [hD' i i]
      simp [h_arg_1052]
    · intro j _ hj
      rw [hD' i j]
      simp [Ne.symm hj]
    · simp
  have hy0 : y ≠ 0 := by
    intro h
    apply hq
    rw [← hlo_117, h, map_zero]
  have h_loc_12675 : exists_section_derivative_matrix D (Function.update u i y) = q * exists_section_derivative_matrix D u := by
    rw [hmul, (hF K n D' u).1 hD' i y, hlo_117]
  have h_loc_17436 : ∏ l, (Function.update u i y l)⁻¹ = (∏ l, (u l)⁻¹) * u i * y⁻¹ := by
    have h1 : (fun l => (Function.update u i y l)⁻¹) = Function.update (fun l => (u l)⁻¹) i y⁻¹ := by
      funext l
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [Function.update_of_ne h]
    rw [h1, Finset.prod_update_of_mem (Finset.mem_univ i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) (fun l => (u l)⁻¹)]
    field_simp
  have hV : derivation_height D (Function.update u i y) = q * exists_section_derivative_matrix D u * ((∏ l, (u l)⁻¹) * u i * y⁻¹) := by
    rw [derivation_height_eq_det_mul_prod_inv, h_loc_12675, h_loc_17436]
  refine ⟨hui, hy0, ?_, ?_⟩
  · rw [hV, blo_104]
    field_simp
  · rw [hV]
    exact mul_ne_zero (mul_ne_zero hq h_loc_2086) (mul_ne_zero (mul_ne_zero height_bound_prod hui) (inv_ne_zero hy0))

end Algebra

section Place_1
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

private theorem non_102 (m : ℤ) : v (m : E) ≤ 1 := by
  have log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, v (k : E) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact log_height_nat_cast_le_finrank_mul _
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact log_height_nat_cast_le_finrank_mul _

private theorem finite_place_aeval_le_one {ι : Type} (w : ι → E) (hw : ∀ j, v (w j) ≤ 1) (p : MvPolynomial ι ℤ) :
    v (aeval w p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [aeval_C] using non_102 v a
  | add p q hp hq => rw [map_add]; exact (FinitePlace.add_le v _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, aeval_X, map_mul]; exact (mul_le_mul hp (hw j) (apply_nonneg v _) zero_le_one).trans (le_of_eq (one_mul 1))

private theorem valuation_int_eq_one_of_factorial {N : ℕ} (hN : v (N.factorial : E) = 1) (m : ℤ) (hm : m ≠ 0) (hle : m.natAbs ≤ N) :
    v (m : E) = 1 := by
  have log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, v (k : E) ≤ 1 := fun k => by exact_mod_cast non_102 v k
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Int.natAbs_pos.mpr hm) hle
  have height_bound_prod : v (m.natAbs : E) * v (t : E) = 1 := by
    rw [← map_mul, ← Nat.cast_mul, ← ht]; exact hN
  have h1 : v (m.natAbs : E) = 1 := by
    have ha := log_height_nat_cast_le_finrank_mul m.natAbs
    have hb := log_height_nat_cast_le_finrank_mul t
    have ha0 := apply_nonneg v (m.natAbs : E)
    by_contra eva_108
    have : v (m.natAbs : E) < 1 := lt_of_le_of_ne ha eva_108
    nlinarith [mul_le_mul_of_nonneg_left hb ha0]
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact h1
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact h1

private theorem valuation_leading_coeff_lt_one {n : ℕ} (W : Polynomial (MvPolynomial (Fin n) ℤ)) (w : Fin n → E)
    (hw : ∀ j, v (w j) ≤ 1) (x : E) (hx : 1 < v x) (h0 : W.eval₂ (aeval w).toRingHom x = 0) :
    v (aeval w W.leadingCoeff) < 1 := by
  have hx0 : 0 < v x := by linarith
  have key : ∀ m, v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k) * v x ≤ v x ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : v (aeval w (W.coeff m) * x ^ m) ≤ v x ^ m := by
        rw [map_mul, map_pow]
        calc v (aeval w (W.coeff m)) * v x ^ m ≤ 1 * v x ^ m :=
              mul_le_mul_of_nonneg_right (finite_place_aeval_le_one v w hw _) (pow_nonneg hx0.le _)
          _ = v x ^ m := one_mul _
      have hxm : v x ^ m ≤ v x ^ (m + 1) := pow_le_pow_right₀ hx.le (Nat.le_succ m)
      calc v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k + aeval w (W.coeff m) * x ^ m) * v x
          ≤ max (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k)) (v (aeval w (W.coeff m) * x ^ m)) * v x :=
            mul_le_mul_of_nonneg_right (FinitePlace.add_le v _ _) hx0.le
        _ ≤ v x ^ (m + 1) := by
            rcases le_total (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k))
              (v (aeval w (W.coeff m) * x ^ m)) with hle | hle
            · rw [max_eq_right hle, pow_succ]
              exact mul_le_mul_of_nonneg_right hm hx0.le
            · rw [max_eq_left hle]; exact ih.trans hxm
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
  have hd : aeval w W.leadingCoeff * x ^ W.natDegree =
      -∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k := eq_neg_of_add_eq_zero_right h0
  have wed_100 : v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x ≤ v x ^ W.natDegree := by
    have h := key W.natDegree
    have hd' : ∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k =
        -(aeval w W.leadingCoeff * x ^ W.natDegree) := by rw [hd, neg_neg]
    rwa [hd', map_neg_eq_map, map_mul, map_pow] at h
  have hpos : 0 < v x ^ W.natDegree := pow_pos hx0 _
  have hc0 := apply_nonneg v (aeval w W.leadingCoeff)
  have h2 : v (aeval w W.leadingCoeff) * v x ≤ 1 := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    have : v x ^ W.natDegree < v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x := by nlinarith
    linarith
  nlinarith

private theorem exists_homogeneous_relation {n : ℕ} {r : MvPolynomial (Fin n) ℤ} (hd : r.totalDegree ≠ 0) :
    ∃ i, pderiv i r ≠ 0 := by
  obtain ⟨m, hm, j, hj⟩ : ∃ m ∈ r.support, ∃ j, m j ≠ 0 := by
    by_contra hc
    exact hd ((totalDegree_eq_zero_iff (p := r)).mpr fun m hm j => by_contra fun hj => hc ⟨m, hm, j, hj⟩)
  refine ⟨j, fun h => ?_⟩
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  have h1 := congrArg (fun p : MvPolynomial (Fin n) ℤ => p.coeff (m - Finsupp.single j 1)) h
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at h1
  have h0 : (0 : MvPolynomial (Fin n) ℤ).coeff (m - Finsupp.single j 1) = 0 := by simp
  rw [h0] at h1
  have h2 : (((m - Finsupp.single j 1 : Fin n →₀ ℕ) j : ℤ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) h2 h1

private theorem total_degree_pderiv_le_of_le_succ {n : ℕ} (r : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    (pderiv i r).totalDegree + 1 ≤ r.totalDegree ∨ pderiv i r = 0 := by
  by_cases h : pderiv i r = 0
  · exact Or.inr h
  left
  have key : ∀ m ∈ (pderiv i r).support, (m.sum fun _ e => e) + 1 ≤ r.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ r.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have h1 := le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i r).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
  have h1 := key m hm
  have h2 : (pderiv i r).totalDegree ≤ r.totalDegree - 1 := Finset.sup_le fun m hm => by
    have := key m hm
    omega
  omega

private theorem valuation_aeval_eq_one_of_degree_zero {n : ℕ} (w : Fin n → E) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) {b : ℕ} {r : MvPolynomial (Fin n) ℤ}
    (hb : Bounded_1 b r) (h_le_6898 : b ≤ M) (hr : r ≠ 0) (hd : r.totalDegree = 0) : v (aeval w r) = 1 := by
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  have h0 : r.coeff 0 ≠ 0 := by
    intro h
    apply hr
    rw [hd, h, C_0]
  rw [hd, aeval_C, algebraMap_int_eq, eq_intCast]
  apply hM _ h0
  have h1 : (r.coeff 0).natAbs ≤ 2 ^ b :=
    le_trans (Finset.single_le_sum (f := fun a => (r.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h0)) hb.2
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) h_le_6898)

private theorem bounded_polynomial_valuation_estimate {n : ℕ} (w : Fin n → E) (hw : ∀ j, v (w j) ≤ 1) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) :
    ∀ (k b : ℕ) (r : MvPolynomial (Fin n) ℤ), r.totalDegree ≤ k → 2 ^ k * b ≤ M → Bounded_1 b r → r ≠ 0 →
      v (aeval w r) < 1 → ∃ (r' : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded_1 (2 ^ k * b) r' ∧
        v (aeval w r') < 1 ∧ v (aeval w (pderiv i r')) = 1 := by
  intro k
  induction k with
  | zero =>
    intro b r hd residue_matrix_finset_property hb hr0 hlt
    have := valuation_aeval_eq_one_of_degree_zero v w M hM hb (by simpa using residue_matrix_finset_property) hr0 (by omega)
    linarith
  | succ k ih =>
    intro b r hd residue_matrix_finset_property hb hr0 hlt
    have h_loc_1268 : b ≤ 2 ^ (k + 1) * b := Nat.le_mul_of_pos_left b (by positivity)
    by_cases has_matrix_derivative_at_ratio : r.totalDegree = 0
    · have := valuation_aeval_eq_one_of_degree_zero v w M hM hb (h_loc_1268.trans residue_matrix_finset_property) hr0 has_matrix_derivative_at_ratio
      linarith
    obtain ⟨i, hi⟩ := exists_homogeneous_relation has_matrix_derivative_at_ratio
    by_cases h1 : v (aeval w (pderiv i r)) = 1
    · exact ⟨r, i, (bombieri_lang_height_conjecture_holds_1 (Fin n) (Fin n) b _ r r).1 h_loc_1268 hb, hlt, h1⟩
    · have hlt' : v (aeval w (pderiv i r)) < 1 := lt_of_le_of_ne (finite_place_aeval_le_one v w hw _) h1
      have exists_weighted_homogeneous_monic_relation : (pderiv i r).totalDegree ≤ k := by
        rcases total_degree_pderiv_le_of_le_succ r i with h | h
        · omega
        · exact absurd h hi
      have h_le_1138 : 2 ^ k * (2 * b) ≤ M := by rw [← mul_assoc, ← pow_succ]; exact residue_matrix_finset_property
      obtain ⟨r', i', h_loc_21736, h2', h_loc_24669⟩ :=
        ih (2 * b) (pderiv i r) exists_weighted_homogeneous_monic_relation h_le_1138 ((bombieri_lang_height_conjecture_holds_1 (Fin n) (Fin n) b b r r).2.2.2.2.2.2.2.2.1 hb i) hi hlt'
      exact ⟨r', i', by rwa [pow_succ, mul_assoc], h2', h_loc_24669⟩

end Place_1

section CommonModulusApproximation_1

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  have h := (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem bounded_pderiv_3 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem bounded_variable_mul {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (i : σ) :
    Bounded_1 (1 + g) (X i * P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 g (X i) P).2.2.2.2.2.2.1 ((bombieri_lang_height_conjecture_holds_1 σ σ 1 g (X i) P).2.2.1 i) hP

private theorem height_bound_option_equiv_left_1 {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (hP : Bounded_1 g P) :
    height_polynomial_bound g (optionEquivLeft ℤ σ P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hP

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, effective_form_bound_mono h hb, he⟩

private theorem differential_coordinate_criterion {n : ℕ} {X : Mie_100 n} {E : Type} [Field E] {z : AbsoluteValueExtensionPoint X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.DifferentialCoordinateSystem z e) : X.DifferentialCoordinateSystem z e' :=
  fun f hf => hz f (alg_111 h hf)

private theorem weighted_absolute_value_extension_val_zero {K E : Type} [Field K] [Field E] (z : AbsoluteValueExtensionPoint K E) : z.val 0 = 0 := by
  unfold AbsoluteValueExtensionPoint.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem eval_option_polynomial_as_sum {σ R : Type} [CommRing R] (P : MvPolynomial (Option σ) ℤ) (y : R) (w : σ → R) :
    aeval (fun o : Option σ => o.elim y w) P = (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y := by
  have h : ((Polynomial.eval₂RingHom (aeval w).toRingHom y).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) =
      (aeval (fun o : Option σ => o.elim y w)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact (RingHom.congr_fun h P).symm

end CommonModulusApproximation_1

theorem number_field_intermediate_field_condition_4 : vojta_condition := by
  intro hF G G' hL hS hV s n X E _ _ z v u x commuting_matrix_polynomial_relation hgen hfac hframe hunit hx hxv
  obtain ⟨-, h_loc_22492, hlo_138, -⟩ := hS
  have hG := hL.1
  have hns : n ≤ s := commuting_matrix_polynomial_relation.2.1
  let B : FinitelyIndexedField := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hind : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim x u) := by
    intro h
    have h1 := h.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_option, Cardinal.mk_fin] at h1
    have h2 : n + 1 ≤ n := by exact_mod_cast h1
    omega
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hlo_138 B (s + 1) (Option (Fin n)) (fun o => o.elim x u)
    ⟨by simp [B]; omega, by simp; omega, fun o => by
      cases o with
      | none => exact alg_111 (by omega) hx
      | some l => exact alg_111 (by omega) (hframe.1 l)⟩ hind
  set W := optionEquivLeft ℤ (Fin n) H with hW
  have h_le_6269 : height_polynomial_bound (G (s + 1)) W := height_bound_option_equiv_left_1 h_loc_24104
  have h_ne_zero_699 : W ≠ 0 := fun h => h_ne_zero_173 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  set constantZero_1 := G (s + 1) with hB0
  set vector_submodule_of_matrix := 2 ^ constantZero_1 * constantZero_1 * 2 with hB1
  set g := s + vector_submodule_of_matrix + 1 with hg
  have hp2 : ∀ b, 2 ^ (b + 2) ≤ G b := fun b => (Nat.pow_le_pow_left (by omega) _).trans (hG.2 b)
  have hlt : ∀ b, b < G b := fun b => by have := hp2 b; have := Nat.lt_two_pow_self (n := b + 2); omega
  have h_loc_1503 : Monotone (fun k => G^[k] s) := monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (hlt _).le
  have hL' : ∀ {x : ℕ}, x ≤ G (G (G (G (G (G s))))) → x ≤ G' s := fun hx =>
    (hx.trans (h_loc_1503 (show 6 ≤ 99 by norm_num))).trans (hL.2 s)
  have e2 : constantZero_1 ≤ G (G s) := hG.1 (hlt s)
  have spe_100 : vector_submodule_of_matrix ≤ G (G (G s)) := by
    refine le_trans ?_ ((hG.2 constantZero_1).trans (hG.1 e2))
    calc 2 ^ constantZero_1 * constantZero_1 * 2 ≤ (constantZero_1 + 2) ^ constantZero_1 * (constantZero_1 + 2) * (constantZero_1 + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) constantZero_1) (by omega)) (by omega)
      _ = (constantZero_1 + 2) ^ (constantZero_1 + 2) := by ring
  have finite_prime_condition_of_max_valuation_diff : G vector_submodule_of_matrix ≤ G (G (G (G s))) := hG.1 spe_100
  have hsB : s ≤ vector_submodule_of_matrix := by
    have h1 := hlt (s + 1)
    have h2 : constantZero_1 ≤ vector_submodule_of_matrix := by rw [hB1]; have := Nat.one_le_two_pow (n := constantZero_1); nlinarith
    omega
  have eg : g ≤ G vector_submodule_of_matrix := by
    have h1 := hp2 vector_submodule_of_matrix
    have h2 := Nat.lt_two_pow_self (n := vector_submodule_of_matrix)
    have h3 : 2 ^ (vector_submodule_of_matrix + 2) = 4 * 2 ^ vector_submodule_of_matrix := by ring
    omega
  have hb1 : 2 ^ vector_submodule_of_matrix ≤ G' s := hL' (((Nat.pow_le_pow_right (by norm_num) (by omega : vector_submodule_of_matrix ≤ vector_submodule_of_matrix + 2)).trans
    (hp2 vector_submodule_of_matrix)).trans (finite_prime_condition_of_max_valuation_diff.trans ((hlt _).le.trans (hlt _).le)))
  have hb2 : G g ≤ G' s := hL' ((hG.1 (eg.trans finite_prime_condition_of_max_valuation_diff)).trans (hlt _).le)
  have h_mem_2364 : G (G g) ≤ G' s := hL' (hG.1 (hG.1 (eg.trans finite_prime_condition_of_max_valuation_diff)))
  have hsg : s ≤ g := by omega
  have h_le_7478 : g ≤ G g := (hlt g).le
  obtain ⟨-, hinv, com_102⟩ := hV (G g) n X E z (by omega) (differential_coordinate_criterion h_mem_2364 hgen)
  have hu' : ∀ l, Alg_102 (G g) X.τ (u l) := fun l => alg_111 (by omega) (hframe.1 l)
  set w := z.val ∘ u with hw
  have hw1 : ∀ j, v (w j) ≤ 1 := fun j => (hunit j).le
  have hrel : W.eval₂ (aeval w).toRingHom (z.val x) = 0 := by
    have h := ((com_102 (Option (Fin n)) (fun o => o.elim x u) (fun o => by
      cases o with
      | none => exact alg_111 (by omega) hx
      | some l => exact hu' l)).1 H).1
    rw [h_loc_17913, weighted_absolute_value_extension_val_zero] at h
    have h' : (z.val ∘ fun o : Option (Fin n) => o.elim x u) = fun o => o.elim (z.val x) w := by
      funext o; cases o <;> rfl
    rw [h', eval_option_polynomial_as_sum] at h
    exact h.symm
  have hlead := valuation_leading_coeff_lt_one v W w hw1 (z.val x) hxv hrel
  have hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ vector_submodule_of_matrix → v (m : E) = 1 :=
    fun m hm hle => valuation_int_eq_one_of_factorial v hfac m hm (hle.trans hb1)
  obtain ⟨r, i, computability_principle_3, h_lt_771, hdr⟩ := bounded_polynomial_valuation_estimate v w hw1 vector_submodule_of_matrix hM constantZero_1 constantZero_1 W.leadingCoeff (h_le_6269.2 _).1
    (by rw [hB1]; omega) (h_le_6269.2 _) (Polynomial.leadingCoeff_ne_zero.mpr h_ne_zero_699) hlead
  have h_loc_8883 : z.val (aeval u (pderiv i r)) = aeval w (pderiv i r) := ((com_102 (Fin n) u hu').1 _).1
  have tan_101 : aeval u (pderiv i r) ≠ 0 := by
    intro h
    rw [h, weighted_absolute_value_extension_val_zero] at h_loc_8883
    rw [← h_loc_8883, map_zero] at hdr
    exact zero_ne_one hdr
  obtain ⟨hui, hy0, heq, eva_108⟩ := derivation_height_eq_ratio hF X.D u i r hframe.2 tan_101
  have h_loc_21209 : Bounded_1 g r := effective_form_bound_mono (by omega) computability_principle_3
  have hbg : Bounded_1 g (MvPolynomial.X i * pderiv i r) := effective_form_bound_mono (by omega) (bounded_variable_mul (bounded_pderiv_3 computability_principle_3 i) i)
  have hQ : ∀ (a b : MvPolynomial (Fin n) ℤ) (y : X.K), Bounded_1 g a → Bounded_1 g b → aeval u b ≠ 0 →
      aeval u b * y = aeval u a → Alg_102 (G g) X.τ y := fun a b y ha hb analytic_polynomial_condition_of_special_linear hy =>
    (h_loc_22492 B g (Fin n)).1 u y (fun l => alg_111 hsg (hframe.1 l)) ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hy⟩
  have hbu : aeval u (MvPolynomial.X i * pderiv i r) = u i * aeval u (pderiv i r) := by simp
  have exc_101 : u i * aeval u (pderiv i r) ≠ 0 := mul_ne_zero hui tan_101
  have hy : Alg_102 (G g) X.τ (aeval u r) := hQ r 1 _ h_loc_21209 (bounded_of_variable_or_constant g) (by simp) (by simp)
  have ht : Alg_102 (G g) X.τ (u i * aeval u (pderiv i r)) :=
    hQ (MvPolynomial.X i * pderiv i r) 1 _ hbg (bounded_of_variable_or_constant g) (by simp) (by rw [hbu]; simp)
  have h_loc_3363 : Alg_102 (G g) X.τ (u i * aeval u (pderiv i r))⁻¹ :=
    hQ 1 (MvPolynomial.X i * pderiv i r) _ (bounded_of_variable_or_constant g) hbg (by rwa [hbu]) (by rw [hbu, mul_inv_cancel₀ exc_101, map_one])
  have hc : Alg_102 (G g) X.τ (aeval u r / (u i * aeval u (pderiv i r))) :=
    hQ r (MvPolynomial.X i * pderiv i r) _ h_loc_21209 hbg (by rwa [hbu]) (by rw [hbu, mul_div_cancel₀ _ exc_101])
  refine ⟨Function.update u i (aeval u r), aeval u r / (u i * aeval u (pderiv i r)), ⟨fun l => ?_, eva_108⟩, ?_,
    alg_111 hb2 hc, heq, ?_⟩
  · rcases eq_or_ne l i with rfl | h
    · rw [Function.update_self]; exact alg_111 hb2 hy
    · rw [Function.update_of_ne h]; exact alg_111 (by omega) (hframe.1 l)
  · exact div_mem (adjoin_root_elim_eq u r)
      (mul_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (adjoin_root_elim_eq u _))
  ·
    obtain ⟨-, htv⟩ := hinv _ exc_101 ht
    have corrected_block_eq_scaled_eval : aeval u r / (u i * aeval u (pderiv i r)) =
        aeval (fun o : Option (Fin n) => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (MvPolynomial.X none * rename some r) := by
      rw [map_mul, aeval_X, aeval_rename]
      simp only [Option.elim, div_eq_mul_inv]
      rw [mul_comm]
      rfl
    have h_le_1258 := ((com_102 (Option (Fin n)) (fun o => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (fun o => by
      cases o with
      | none => exact h_loc_3363
      | some l => exact hu' l)).1 (MvPolynomial.X none * rename some r)).1
    have h_loc_7030 : z.val (u i * aeval u (pderiv i r)) = w i * aeval w (pderiv i r) := by
      rw [← hbu, ((com_102 (Fin n) u hu').1 _).1]; simp [hw]
    rw [← corrected_block_eq_scaled_eval, map_mul, aeval_X, aeval_rename] at h_le_1258
    simp only [Function.comp_apply, Option.elim] at h_le_1258
    rw [h_le_1258, htv, h_loc_7030, map_mul, map_inv₀, map_mul, hdr]
    change (v (w i) * 1)⁻¹ * v (aeval w r) < 1
    rw [show v (w i) = 1 from hunit i]
    simpa using h_lt_771

end w_arith.PolynomialLinearAlgebra_1.Cone
