import P.DedekindLiftCondition_M53534
import P.DerivationMvPolynomialAeval_M95559
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section
namespace w_arith.HeightOneArithmetic
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.polynomial_submodule_integrality_condition w_arith.NumberFieldProjectiveHeights

private def iterated_polynomial_size {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_eq_sum_of_support_subset_2 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : iterated_polynomial_size P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nested_polynomial_size_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 (support_add (p := P) (q := Q)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem polynomial_size_monomial_le {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    iterated_polynomial_size (monomial m c) = c.natAbs := by
  classical
  unfold iterated_polynomial_size
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem polynomial_size_one_1 {σ : Type} : iterated_polynomial_size (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, polynomial_size_monomial_le]; rfl

private theorem polynomial_size_variable {σ : Type} (a : σ) : iterated_polynomial_size (X a : MvPolynomial σ ℤ) = 1 := by
  rw [show (X a : MvPolynomial σ ℤ) = monomial (Finsupp.single a 1) 1 from rfl, polynomial_size_monomial_le]; rfl

private theorem polynomial_size_sum_le_1 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  refine Finset.induction_on s (by simp [iterated_polynomial_size]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem nested_polynomial_size_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := by
  calc iterated_polynomial_size (P * Q)
      = iterated_polynomial_size (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, iterated_polynomial_size (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := polynomial_size_sum_le_1 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (polynomial_size_sum_le_1 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => polynomial_size_monomial_le _ _))
    _ = iterated_polynomial_size P * iterated_polynomial_size Q := by
        unfold iterated_polynomial_size
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem polynomial_size_pow_le {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) :
    iterated_polynomial_size (P ^ k) ≤ iterated_polynomial_size P ^ k := by
  induction k with
  | zero => simp [polynomial_size_one_1]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (nested_polynomial_size_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem polynomial_size_prod_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∏ j ∈ s, f j) ≤ ∏ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  refine Finset.induction_on s (by simp [polynomial_size_one_1]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (nested_polynomial_size_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem total_degree_aeval_le_of_weighted_homogeneous {σ τ R : Type} [CommRing R] (P : MvPolynomial σ ℤ)
    (s : σ → MvPolynomial τ R) (hs : ∀ i, (s i).totalDegree ≤ 1) :
    (aeval s P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m i) (hs i)))
    (le_trans (le_of_eq ?_) (le_totalDegree hm))
  simp only [mul_one]
  rfl

private theorem bounded_aeval_of_linear_size_one {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (s : σ → MvPolynomial τ ℤ) (hs : ∀ i, (s i).totalDegree ≤ 1 ∧ iterated_polynomial_size (s i) ≤ 1) :
    Bounded_1 g (aeval s P) := by
  refine ⟨(total_degree_aeval_le_of_weighted_homogeneous P s fun i => (hs i).1).trans hP.1, ?_⟩
  show iterated_polynomial_size _ ≤ _
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (polynomial_size_sum_le_1 _ _).trans (le_trans (Finset.sum_le_sum fun m _ => ?_) hP.2)
  rw [aeval_monomial, algebraMap_eq]
  refine (nested_polynomial_size_mul_le _ _).trans ?_
  rw [C_apply, polynomial_size_monomial_le]
  refine le_trans (Nat.mul_le_mul_left _ ((polynomial_size_prod_le _ _).trans ?_)) (le_of_eq (mul_one _))
  calc ∏ i ∈ m.support, iterated_polynomial_size (s i ^ m i) ≤ ∏ i ∈ m.support, 1 :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ =>
          (polynomial_size_pow_le _ _).trans ((Nat.pow_le_pow_left (hs i).2 _).trans (le_of_eq (one_pow _)))
    _ = 1 := Finset.prod_const_one

private theorem eval_comp_aeval_int {σ τ R L : Type} [CommRing R] [CommRing L] (ρ : R →+* L) (v : τ → L)
    (s : σ → MvPolynomial τ R) (f : MvPolynomial σ ℤ) :
    eval₂ ρ v (aeval s f) = aeval (fun i => eval₂ ρ v (s i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp; exact map_intCast (eval₂Hom ρ v) a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_aeval {σ τ L : Type} [CommRing L] (w : τ → L) (s : σ → MvPolynomial τ ℤ)
    (f : MvPolynomial σ ℤ) : aeval w (aeval s f) = aeval (fun i => aeval w (s i)) f :=
  eval_comp_aeval_int (algebraMap ℤ L) w s f

private theorem aeval_int_comp_ring_hom {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (v : σ → R)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (v i)) H = φ (aeval v H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem partial_specialize_right {σ R : Type} [CommRing R] [DecidableEq σ] (θ : R) (i : σ)
    (Φ : MvPolynomial (Option σ) ℤ) :
    pderiv i (aeval (fun o : Option σ => o.elim (C θ) X) Φ : MvPolynomial σ R) =
      aeval (fun o : Option σ => o.elim (C θ) X) (pderiv (some i) Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [Derivation.leibniz, hp]
    | some j => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply]; split_ifs <;> simp

private def extend_coordinates_one {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : Fin (n + 2) → L :=
  Fin.cons (α := fun _ => L) 1 (Fin.snoc (α := fun _ => L) (fun j => v (some j)) (v none))

private theorem extend_coordinates_zero {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : extend_coordinates_one v 0 = 1 := by
  simp [extend_coordinates_one]

private theorem extend_coordinates_last {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) :
    extend_coordinates_one v (Fin.last _) = v none := by
  rw [← Fin.succ_last]; simp [extend_coordinates_one]

private theorem extend_coordinates_succ {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    extend_coordinates_one v j.succ.castSucc = v (some j) := by
  rw [← Fin.succ_castSucc]; simp [extend_coordinates_one]

private theorem extend_coordinates_one_succ {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    extend_coordinates_one v j.castSucc.succ = v (some j) := by
  simp [extend_coordinates_one]

private theorem fin_endpoints_and_interior {n : ℕ} {p : Fin (n + 2) → Prop} (h0 : p 0) (hl : p (Fin.last _))
    (hs : ∀ j : Fin n, p j.succ.castSucc) (i : Fin (n + 2)) : p i := by
  refine Fin.cases h0 (fun k => ?_) i
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Fin.succ_last]; exact hl
  · rw [Fin.succ_castSucc]; exact hs j

private theorem extend_coordinates_one_recover {L : Type} [One L] {n : ℕ} (u : Fin (n + 2) → L) (hu : u 0 = 1) :
    extend_coordinates_one (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc) = u := by
  funext i
  refine fin_endpoints_and_interior (p := fun i => extend_coordinates_one _ i = u i) ?_ ?_ (fun j => ?_) i
  · rw [extend_coordinates_zero, hu]
  · rw [extend_coordinates_last]; rfl
  · rw [extend_coordinates_succ]; rfl

private def lifted_polynomial_variables (n : ℕ) : Option (Fin (n + 2)) → MvPolynomial (Option (Option (Fin n))) ℤ :=
  fun o => o.elim (X none) (extend_coordinates_one fun o' => X (some o'))

private theorem coordinate_substitution_degree_and_size (n : ℕ) (o : Option (Fin (n + 2))) :
    (lifted_polynomial_variables n o).totalDegree ≤ 1 ∧ iterated_polynomial_size (lifted_polynomial_variables n o) ≤ 1 := by
  cases o with
  | none => exact ⟨(totalDegree_X _).le, (polynomial_size_variable _).le⟩
  | some i =>
    refine fin_endpoints_and_interior (p := fun i => (lifted_polynomial_variables n (some i)).totalDegree ≤ 1 ∧
      iterated_polynomial_size (lifted_polynomial_variables n (some i)) ≤ 1) ?_ ?_ (fun j => ?_) i
    · simp only [lifted_polynomial_variables, Option.elim, extend_coordinates_zero, totalDegree_one, polynomial_size_one_1]; omega
    · simp only [lifted_polynomial_variables, Option.elim, extend_coordinates_last]
      exact ⟨(totalDegree_X _).le, (polynomial_size_variable _).le⟩
    · simp only [lifted_polynomial_variables, Option.elim, extend_coordinates_succ]
      exact ⟨(totalDegree_X _).le, (polynomial_size_variable _).le⟩

private theorem eval_nested_specialization {k L : Type} [Field k] [CommRing L] {n : ℕ} (θ : k)
    (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ) (ρ : k →+* L) (v : Option (Fin n) → L) :
    eval₂ ρ v (aeval (fun o : Option (Option (Fin n)) => o.elim (C θ) X) (aeval (lifted_polynomial_variables n) Φ)) =
      eval₂ ρ (extend_coordinates_one v) (aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ) := by
  rw [eval_comp_aeval_int, aeval_aeval, eval_comp_aeval_int]
  refine congrArg (fun w => aeval w Φ) (funext fun o => ?_)
  cases o with
  | none => simp [lifted_polynomial_variables]
  | some i =>
    refine fin_endpoints_and_interior (p := fun i => aeval (fun o => eval₂ ρ v (Option.elim o (C θ) X))
      (lifted_polynomial_variables n (some i)) = eval₂ ρ (extend_coordinates_one v) (Option.elim (some i) (C θ) X)) ?_ ?_ (fun j => ?_) i
    · simp [lifted_polynomial_variables, extend_coordinates_zero]
    · simp [lifted_polynomial_variables, extend_coordinates_last]
    · simp [lifted_polynomial_variables, extend_coordinates_succ, extend_coordinates_one_succ]

private theorem homogeneous_eq_zero_of_affine_vanishing {k : Type} [Field k] [Infinite k] {n N : ℕ}
    {Ψ : MvPolynomial (Fin (n + 2)) k} (hΨ : Ψ.IsHomogeneous N)
    (h : ∀ u : Fin (n + 2) → k, u 0 = 1 → eval u Ψ = 0) : Ψ = 0 := by
  have hX : X 0 * Ψ = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, eval_X, map_zero]
    by_cases hw : w 0 = 0
    · rw [hw, zero_mul]
    have hu : w = w 0 • fun i => w i / w 0 := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := AffineRatioCover.eval2_smul_of_is_homogeneous_2 hΨ (RingHom.id k) (w 0) fun i => w i / w 0
    rw [← hu] at h2
    have h3 : eval (fun i => w i / w 0) Ψ = 0 := h _ (div_self hw)
    change w 0 * eval₂ (RingHom.id k) w Ψ = 0
    rw [h2]
    change w 0 * (w 0 ^ N * eval (fun i => w i / w 0) Ψ) = 0
    rw [h3, mul_zero, mul_zero]
  exact (mul_eq_zero.1 hX).resolve_left (X_ne_zero _)

private theorem exists_homogeneous_affine_extension {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin (n + 2)) k) :
    ∃ (D : ℕ) (H : MvPolynomial (Fin (n + 2)) k), H.IsHomogeneous D ∧
      ∀ (L : Type) [CommRing L] (ρ : k →+* L) (u : Fin (n + 2) → L), u 0 = 1 →
        eval₂ ρ u H = eval₂ ρ u p := by
  refine ⟨p.totalDegree, ∑ d ∈ Finset.range (p.totalDegree + 1),
    X 0 ^ (p.totalDegree - d) * homogeneousComponent d p, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hd' : d ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have := (isHomogeneous_X_pow (R := k) (0 : Fin (n + 2)) (p.totalDegree - d)).mul
      (homogeneousComponent_isHomogeneous d p)
    rwa [Nat.sub_add_cancel hd'] at this
  · intro L _ ρ u hu
    conv_rhs => rw [← sum_homogeneousComponent p]
    simp [hu]

private theorem exists_denominator_valuation_subring {K : Type} [Field K] {m : ℕ} (O : ValuationSubring K) (x : Fin (m + 1) → K)
    (hx : ∀ b, x b ≠ 0) : ∃ b, ∀ i, x i / x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (x i)) ⟨0, Finset.mem_univ _⟩
  refine ⟨b, fun i => ?_⟩
  have hvb : O.valuation (x b) ≠ 0 := (Valuation.ne_zero_iff _).2 (hx b)
  rw [← ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x i) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        by gcongr ?_ * _; exact hb i (Finset.mem_univ _)
    _ = 1 := mul_inv_cancel₀ hvb

private theorem bounded_of_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (h : g ≤ g') :
    Bounded_1 g' P := (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem variable_bounded_1 {σ : Type} (a : σ) : Bounded_1 1 (X a : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 a

private theorem bounded_constant_one {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  have := (bombieri_lang_height_conjecture_holds_1 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at this

private theorem bounded_variable_sub {σ : Type} (a : σ) {Q : MvPolynomial σ ℤ} (hQ : Bounded_1 1 Q) :
    Bounded_1 2 (X a - Q) := by
  rw [sub_eq_add_neg]
  exact (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X a) (-Q)).2.2.2.2.2.1 (variable_bounded_1 a) ((bombieri_lang_height_conjecture_holds_1 σ σ 1 1 Q Q).2.2.2.2.1 hQ)

private theorem bounded_mul_of_bounded_1 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_product_variables {σ : Type} {n : ℕ} (t : Fin n → σ) :
    Bounded_1 n (∏ l, (X (t l) : MvPolynomial σ ℤ)) := by
  have := ((bombieri_lang_height_conjecture_holds_1 σ (Fin n) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun l => X (t l))
    fun l _ => variable_bounded_1 (t l)).2
  simpa using this

private theorem bounded_pderiv_2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) := (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem bounded_rename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (f : σ → τ) :
    Bounded_1 g (rename f P) := (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private def normalized_generating_coordinates (P : Pair) (z : Fin (P.n + 2) → P.K) (t : P.K) (h_loc_8439 : z 0 = 1) (hz : ∀ i, z i ≠ 0)
    (ht : t ≠ 0) (hadj : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) z t)) = ⊤) :
    Pair where
  K := P.K
  M := P.n + 2
  x := Fin.snoc (α := fun _ => P.K) z t
  x_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact h_loc_8439
  x_ne b := by
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [Fin.snoc_last]; exact ht
    · rw [Fin.snoc_castSucc]; exact hz i
  integral_comparison_eq := hadj
  n := P.n
  aev_100 := P.aev_100
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem valuation_polynomial_criterion_4 : number_field_polynomial_condition_22 := by
  unfold number_field_polynomial_condition_22 field_error_estimate
  intro prime model residue h_arg_7348 integral_submodule_inequalities A e err lang g k _ _ θ n N Φ Ψ hadj h_ne_zero_1249 hθ hΦ hn hnN hhom eval2_smul_of_is_homogeneous
    F _ _ _ x hx hx0
  have hΨ : Ψ = aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ := rfl
  clear_value Ψ
  beta_reduce
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have h_le_3966 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h_le_1589 : 2 * g ≤ (g + 2) ^ 6 :=
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_loc_9102 : Ψ ≠ 0 := by
    rintro rfl
    have := eval2_smul_of_is_homogeneous (fun _ => 1) fun i => by simp
    exact one_ne_zero (congrFun this 0)
  have hN2 : 2 ≤ N := by omega
  have h_loc_19305 : N ≤ g := by
    rw [← hhom.totalDegree h_loc_9102, hΨ]
    refine (total_degree_aeval_le_of_weighted_homogeneous Φ _ fun o => ?_).trans hΦ.1
    cases o with
    | none => simp
    | some i => exact (totalDegree_X _).le
  have hprime : Prime Ψ := prime k (n + 2) N Ψ (by omega) (by omega) hhom eval2_smul_of_is_homogeneous
  have hlast : pderiv (Fin.last _) Ψ ≠ 0 := AffineRatioCover.homogeneous_gradient_zero_criterion hhom hN2 eval2_smul_of_is_homogeneous _
  obtain ⟨P, h, ⟨W⟩⟩ := model k n N Ψ hN2 hhom hprime hlast
  subst h
  have h_loc_25116 : ∀ h : P.n + 2 = P.n + 2, rename (Fin.cast h) Ψ = Ψ := fun h => by
    rw [Fin.cast_refl]; exact rename_id_apply Ψ
  rw [h_loc_25116] at W
  have h_loc_11021 : eval₂ W.ι W.z Ψ = 0 := (W.tangent_finrank_eq_trdeg_of_adjoin_eq_top N Ψ hhom).2 dvd_rfl
  have hD0 : eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := (W.tangent_finrank_eq_trdeg_of_adjoin_eq_top (N - 1) _ hhom.pderiv).1 h0
    have tan_101 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hlast hq
    have h1 := hhom.pderiv.totalDegree hlast
    rw [hq, totalDegree_mul_of_isDomain hprime.ne_zero tan_101, hhom.totalDegree hprime.ne_zero] at h1
    omega
  have hz : ∀ i, W.z i ≠ 0 := by
    intro i
    obtain ⟨b, hb⟩ := W.exists_theta_mem_mul_with_smul_identity i
    have := P.x_ne b
    rw [W.coordinate_inl_eq_ratio, hb] at this
    exact right_ne_zero_of_mul this
  have h_mem_2243 : W.ι θ ≠ 0 := (map_ne_zero W.ι).2 h_ne_zero_1249
  have h_loc_8137 : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))) = ⊤ := by
    rw [eq_top_iff, ← P.integral_comparison_eq, IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    rw [W.coordinate_inl_eq_ratio b]
    refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨(W.e b).castSucc, by simp⟩)
    have hγ : W.γ b ∈ IntermediateField.adjoin ℚ {θ} := by rw [hadj]; trivial
    have h1 : W.ι.toRatAlgHom (W.γ b) ∈ (IntermediateField.adjoin ℚ {θ}).map W.ι.toRatAlgHom :=
      (IntermediateField.mem_map _).2 ⟨_, hγ, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
    refine IntermediateField.adjoin_le_iff.2 ?_ h1
    rw [Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin _ _ ⟨Fin.last _, by rw [Fin.snoc_last]; rfl⟩
  set D := eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) with hD
  obtain ⟨f, hf⟩ : ∃ f : Fin (P.n + 1) → P.K, ∀ i, f i = W.z i.castSucc / D := ⟨_, fun _ => rfl⟩
  have h_loc_23859 : ∀ i, height_pair_condition P 1 0 (f i) := fun i => by
    rw [hf]; exact integral_submodule_inequalities P _ (residue k P N Ψ W hnN hhom eval2_smul_of_is_homogeneous (Fin.castSucc i))
  set P' := normalized_generating_coordinates P W.z (W.ι θ) W.z_zero hz h_mem_2243 h_loc_8137
  obtain ⟨T, hT⟩ : ∃ T : Fin P.n → Fin (P.n + 2 + 1), ∀ l, T l = l.succ.castSucc.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hxc : ∀ i, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have h_cont_140 : ∀ i : Fin P'.M, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have hxl : P'.x (Fin.last _) = W.ι θ := Fin.snoc_last (α := fun _ => P.K) _ _
  have h_loc_6446 : P'.x ∘ T = fun l => W.z l.succ.castSucc := by funext l; show P'.x (T l) = _; rw [hT, hxc]
  have hv1 : ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)),
      ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1 := fun O b => by
    obtain ⟨j, -⟩ := P.proper; exact ⟨j, by rw [W.empty j, map_one, Valuation.map_one]⟩
  have height_ratio_le : ∀ i, height_pair_condition P' 1 0 (f i) := by
    intro i O b' hO _
    obtain ⟨b, hb⟩ := exists_denominator_valuation_subring O P.x P.x_ne
    obtain ⟨u, hu0, hfu, hunit⟩ := h_loc_23859 i O b hO hb
    refine ⟨u, hu0, ?_, fun _ => hunit (hv1 O b)⟩
    rw [pow_zero, one_mul, pow_one] at hfu ⊢
    exact hfu
  have h_loc_13195 : AlgebraicIndependent ℚ (fun l : Fin P.n => W.z l.succ.castSucc) :=
    AffineRatioCover.algebraic_independent_of_dual_derivations _ (fun j => P.aev_100 j) fun i j => W.dual i j
  have hind : AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) := by
    have : (fun i : Fin P.n => f i.succ / f 0) = fun i => W.z i.succ.castSucc := by
      funext i
      rw [hf, hf, Fin.castSucc_zero, W.z_zero, div_div_div_cancel_right₀ hD0, div_one]
    rw [this]; exact h_loc_13195
  have h_analytic_55 : Bounded_1 g (aeval (lifted_polynomial_variables P.n) Φ) := bounded_aeval_of_linear_size_one hΦ _ (coordinate_substitution_degree_and_size P.n)
  have h_ne_zero_908 : aeval (fun o : Option (Option (Fin P.n)) => o.elim (C θ) X) (aeval (lifted_polynomial_variables P.n) Φ) ≠ 0 := by
    intro h0
    apply h_loc_9102
    refine homogeneous_eq_zero_of_affine_vanishing hhom fun u hu => ?_
    have := eval_nested_specialization θ Φ (RingHom.id k) (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc)
    rw [h0, eval₂_zero, extend_coordinates_one_recover u hu, ← hΨ] at this
    exact this.symm
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hdvd⟩ := h_arg_7348 g k (Option (Fin P.n)) θ _ hθ h_analytic_55 h_ne_zero_908
  have h_loc_9833 : aeval (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc) H = 0 := by
    obtain ⟨r, hr⟩ := hdvd
    have h1 := congrArg
      (eval₂ W.ι (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc)) hr
    rw [eval₂_mul, eval_nested_specialization, extend_coordinates_one_recover _ W.z_zero, ← hΨ, h_loc_11021, zero_mul, eval₂_map] at h1
    rw [aeval_def, show algebraMap ℤ P.K = W.ι.comp (Int.castRingHom k) from Subsingleton.elim _ _]
    exact h1
  have hrel : ∀ b, Alg_102 ((g + 2) ^ 6) (P'.x ∘ T) (P'.x b) := by
    rw [h_loc_6446]
    intro b
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [hxl]
      obtain ⟨H, h_ne_zero_173, h_loc_24104, h_arg_3642⟩ := hθ
      unfold Alg_102 Exceptional_1
      refine ⟨rename (fun _ => none) H, fun h0 => h_ne_zero_173 (rename_injective _ (fun a b _ => Subsingleton.elim a b)
        (by rw [h0, map_zero])), bounded_of_lift (bounded_rename h_loc_24104 _) (by omega), ?_⟩
      rw [aeval_rename]
      have h1 := aeval_int_comp_ring_hom W.ι (fun _ => θ) H
      rw [h_arg_3642, map_zero] at h1
      exact h1
    · rw [h_cont_140]
      refine fin_endpoints_and_interior (p := fun i => Alg_102 ((g + 2) ^ 6) (fun l : Fin P.n => W.z l.succ.castSucc) (W.z i))
        ?_ ?_ (fun j => ?_) i
      · rw [W.z_zero]
        unfold Alg_102 Exceptional_1
        exact ⟨X none - 1, fun h0 => by simpa using congrArg (eval fun _ => (0 : ℤ)) h0,
          bounded_of_lift (bounded_variable_sub none (bounded_constant_one 1)) (by omega), by simp⟩
      · unfold Alg_102 Exceptional_1
        exact ⟨H, h_ne_zero_173, bounded_of_lift h_loc_24104 le_rfl, h_loc_9833⟩
      · unfold Alg_102 Exceptional_1
        exact ⟨X none - X (some j), fun h0 => by simpa using congrArg (eval fun o => o.elim (1 : ℤ) fun _ => 0) h0,
          bounded_of_lift (bounded_variable_sub none (variable_bounded_1 (some j))) (by omega), by simp⟩
  have h_loc_16021 : P.der_117 (fun l => W.z l.succ.castSucc) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ := by
    show (Matrix.of fun a b => P.aev_100 b (W.z a.succ.castSucc) / W.z a.succ.castSucc).det = _
    rw [← Matrix.det_diagonal]
    congr 1
    ext a b
    rw [Matrix.of_apply, W.dual, Matrix.diagonal_apply]
    split_ifs <;> simp
  have blo_104 : P'.der_117 (P'.x ∘ T) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ :=
    (congrArg P.der_117 h_loc_6446).trans h_loc_16021
  obtain ⟨bp, polynomial_estimate_of_embedding_weights⟩ : ∃ bp : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, bp = rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ) :=
    ⟨_, rfl⟩
  have hb : aeval P'.x bp = D := by
    rw [polynomial_estimate_of_embedding_weights]
    show aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ)) = D
    have hpd : pderiv (Fin.last _) Ψ =
        aeval (fun o : Option (Fin (P.n + 2)) => o.elim (C θ) X) (pderiv (some (Fin.last _)) Φ) := by
      rw [hΨ, partial_specialize_right]
    rw [aeval_rename, hD, hpd, eval_comp_aeval_int]
    refine congrArg (fun w => aeval w _) (funext fun o => ?_)
    cases o with
    | none => simp
    | some j => simp
  have h_le_6850 : height_pair_condition_1 ((g + 2) ^ 6) P' T 1 0 f := by
    unfold height_pair_condition_1 height_index_condition
    refine ⟨⟨?_, ?_, hrel, fun _ => bounded_constant_one _⟩, ?_, fun i => ?_⟩
    · show P.n + 2 + 1 ≤ _; omega
    · have h := h_loc_13195; rw [← h_loc_6446] at h; exact h
    · show 1 + 0 + (P.n + 1) ≤ _; omega
    · unfold Quo_100
      refine ⟨X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l), bp,
        bounded_of_lift (bounded_mul_of_bounded_1 (variable_bounded_1 _) (bounded_product_variables T)) (by omega),
        by rw [polynomial_estimate_of_embedding_weights]; exact bounded_of_lift (bounded_rename (bounded_pderiv_2 hΦ _) _) h_le_1589, by rw [hb]; exact hD0, ?_⟩
      rw [hb, pow_one, hf]
      erw [blo_104]
      show D * (W.z i.castSucc / D / ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹) =
        aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))
          (X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ)
      have hA : aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (X (Fin.castSucc (n := P.n + 2) i.castSucc) *
          ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ) =
          W.z i.castSucc * ∏ l : Fin P.n, W.z l.succ.castSucc := by
        simp only [map_mul, map_prod, aeval_X, hT, Fin.snoc_castSucc]
      refine Eq.trans ?_ hA.symm
      rw [Finset.prod_inv_distrib]
      have height_bound_prod : ∏ l : Fin P.n, W.z l.succ.castSucc ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hz _
      field_simp
  set y : Fin (P.n + 2 + 1) → F := Fin.snoc (α := fun _ => F) (fun i => x i / x 0) (algebraMap k F θ) with hy
  have hspec : Specialises_1 P'.x y := by
    show ∀ p : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) p = 0 →
      aeval y p = 0
    intro p hp
    obtain ⟨Dg, H, hH, h_le_2500⟩ := exists_homogeneous_affine_extension
      (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p)
    have hq : ∀ (L : Type) [CommRing L] (ρ : k →+* L) (v : Fin (P.n + 2) → L),
        eval₂ ρ v (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p) =
          aeval (Fin.snoc (α := fun _ => L) v (ρ θ)) p := by
      intro L _ ρ v
      rw [eval_comp_aeval_int]
      refine congrArg (fun w => aeval w p) (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    have h_mem_2001 : eval₂ W.ι W.z H = 0 := by
      rw [h_le_2500 _ W.ι W.z W.z_zero, hq]
      exact hp
    obtain ⟨r, hr⟩ := (W.tangent_finrank_eq_trdeg_of_adjoin_eq_top Dg H hH).1 h_mem_2001
    have hxH : aeval x H = 0 := by rw [hr, map_mul, hx, zero_mul]
    have hu0 : (fun i => x i / x 0) 0 = 1 := div_self hx0
    have hxu : (x 0 • fun i => x i / x 0) = x := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := AffineRatioCover.eval2_smul_of_is_homogeneous_2 hH (algebraMap k F) (x 0) fun i => x i / x 0
    rw [hxu, ← aeval_def, hxH, h_le_2500 F (algebraMap k F) (fun i => x i / x 0) hu0,
      hq F (algebraMap k F) (fun i => x i / x 0)] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hx0)
  have hyT : y ∘ T = fun l => x l.succ.castSucc / x 0 := by
    funext l; show y (T l) = _; rw [hT, hy, Fin.snoc_castSucc]
  have htc : P'.projective_height_1 y = 0 := by
    unfold Pair.projective_height_1
    rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
    intro v
    simp only [finsum_eq_if, ite_eq_right_iff]
    intro wed_100
    obtain ⟨b, hb⟩ := wed_100 ⟨0, Nat.one_pos⟩
    rw [show P'.g ⟨0, Nat.one_pos⟩ = 1 from rfl, show P'.deg ⟨0, Nat.one_pos⟩ = 0 from rfl, map_one, map_one,
      pow_zero] at hb
    exact absurd hb (lt_irrefl _)
  have hxy : Height.logHeight x ≤ Height.logHeight y := by
    have h1 : x = x 0 • (y ∘ Fin.castSucc) := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hy, Fin.snoc_castSucc]
      field_simp
    calc Height.logHeight x = Height.logHeight (y ∘ Fin.castSucc) := by
          conv_lhs => rw [h1]
          exact Height.logHeight_smul_eq_logHeight _ hx0
      _ ≤ Height.logHeight y := Height.logHeight_comp_le _ _
  rcases lang ((g + 2) ^ 6) P' T 1 f h_le_6850 height_ratio_le hind F y hspec with hex | hle
  · left
    exact (congrArg (fun w : Fin P.n → F => Exceptional_1 (e ((g + 2) ^ 6) (Module.finrank ℚ F)) w) hyT).mp hex
  · right
    rw [htc, mul_zero, zero_add] at hle
    exact (div_le_div_of_nonneg_right hxy (Nat.cast_nonneg _)).trans hle

end w_arith.HeightOneArithmetic
