import P.PolynomialExpressionBoundMapOfMonomial_M44092
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AlgebraicCoordinates_1.multivariate_polynomial_analytic_hypothesis
open MvPolynomial E291425
open AlgebraicCoordinates_1.L (bou_100 PositiveTraceInvolution polynomial_expression_bound_map_of_monomials cont_diff_and_polynomial_of_linear_generators polynomial_triple_condition)
section
variable (κ : Type) [Field κ]
def prime_dvd_pull_iff_prime_dvd : Prop := ∀ N (f : E291425.DifferentialLieComparison κ N) (p : GeneratedDegreeBound κ N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def analytic_continuation_condition_1 : Prop := (∀ A B : GeneratedDegreeBound κ 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → κ, n ≠ 0 → Prime (polynomial_expression_bound_map_of_monomials n) ∧ ∀ A : GeneratedDegreeBound κ 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (polynomial_expression_bound_map_of_monomials n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : κ, eval (a • p + b • s) A = 0) → polynomial_expression_bound_map_of_monomials n ∣ A
def polynomial_condition_over_number_field : Prop := ∀ (A B D u : GeneratedDegreeBound κ 2) (n : ℕ), CommonFormallyEtaleHypersurfaceChart A → CommonFormallyEtaleHypersurfaceChart B → CommonFormallyEtaleHypersurfaceChart D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → polynomial_triple_condition A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def arithmetic_polynomial_of_analytic_continuation : Prop := analytic_continuation_condition_1 κ → polynomial_condition_over_number_field κ
def polynomial_boundedness : Prop := ∀ N (f : E291425.DifferentialLieComparison κ N), 2 ≤ f.d → (∀ q, Prime q → bou_100 f q → q ^ (f.d - 1) ∣ f.exists_section_derivative_matrix) ∧
  (∀ q l n, bou_100 (f.pow l) q → bou_100 (f.pow (l * n)) q) ∧
  ∀ s : Finset (GeneratedDegreeBound κ N), (∀ q ∈ s, PositiveTraceInvolution f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def arithmetic_degree_condition_8 : Prop := prime_dvd_pull_iff_prime_dvd κ → polynomial_boundedness κ
def field_valuation_hypothesis : Prop := ∀ q : GeneratedDegreeBound κ 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → κ, v ≠ 0 ∧ n ≠ 0 ∧ polynomial_expression_bound_map_of_monomials n ∣ cont_diff_and_polynomial_of_linear_generators v q ∧
  polynomial_triple_condition (polynomial_expression_bound_map_of_monomials n) (cont_diff_and_polynomial_of_linear_generators w q) q
def arithmetic_coefficient_condition_3 : Prop := analytic_continuation_condition_1 κ → field_valuation_hypothesis κ
def not_bounded_parameter_set_of_prime_cubic : Prop := ∀ (f : E291425.DifferentialLieComparison κ 2) (q : GeneratedDegreeBound κ 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ bou_100 f q
def arithmetic_evaluation_condition_6 : Prop := prime_dvd_pull_iff_prime_dvd κ → analytic_continuation_condition_1 κ → polynomial_condition_over_number_field κ → polynomial_boundedness κ → field_valuation_hypothesis κ → not_bounded_parameter_set_of_prime_cubic κ
end
variable {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ]

theorem exists_prime_below_of_integral {R S : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] (φ : R →+* S)
    (hinj : Function.Injective φ) (hint : φ.IsIntegral) (p : S) (hp : Prime p) :
    ∃ q : R, Prime q ∧ ∀ a, p ∣ φ a ↔ q ∣ a := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨fun x => hint x⟩
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  set P : Ideal S := Ideal.span {p} with h_loc_20177
  set Q : Ideal R := P.under R with h_loc_22225
  have hQ : Q.IsPrime := Ideal.IsPrime.under R P
  have h_ne_zero_983 : Q ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem hp.ne_zero
    (Ideal.mem_span_singleton_self p) (Algebra.IsIntegral.isIntegral p)
  obtain ⟨q, h_loc_1783, hq⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hQ h_ne_zero_983
  have hQ' : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : P.LiesOver Q := ⟨rfl⟩
  have hle : Ideal.span {q} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 h_loc_1783
  obtain ⟨P', h_arg_7491, hP', h_loc_24063⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {q}) P hle
  have h_loc_18915 : Ideal.span {q} = P'.under R := h_loc_24063.over
  have h_ne_186 : P' ≠ ⊥ := by
    intro h
    have hmem : q ∈ P'.under R := h_loc_18915 ▸ Ideal.mem_span_singleton_self q
    rw [h] at hmem
    have : algebraMap R S q = 0 := by simpa [Ideal.mem_comap] using hmem
    exact hq.ne_zero (hinj (by simpa [RingHom.algebraMap_toAlgebra] using this))
  obtain ⟨r, h_arg_13554, hr⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hP' h_ne_186
  have hpr : p ∣ r := Ideal.mem_span_singleton.1 (h_arg_7491 h_arg_13554)
  obtain ⟨c, hc⟩ := hp.irreducible.dvd_symm hr.irreducible hpr
  have h_mem_1170 : p ∈ P' := by rw [hc]; exact P'.mul_mem_right c h_arg_13554
  have h_loc_19951 : P' = P := le_antisymm h_arg_7491 ((Ideal.span_singleton_le_iff_mem _).2 h_mem_1170)
  have h_loc_23490 : Q = Ideal.span {q} := by rw [h_loc_18915, h_loc_19951]
  refine ⟨q, hq, fun a => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← h_loc_23490]
  show φ a ∈ P ↔ a ∈ P.comap (algebraMap R S)
  rfl

theorem eventually_distance_bound_of_rationality : prime_dvd_pull_iff_prime_dvd κ := by
  intro N f p hp
  exact exists_prime_below_of_integral f.pull.toRingHom f.pull_injective f.pull_is_integral p hp
theorem mem_radical_of_vanishes {N : ℕ} (I : Ideal (GeneratedDegreeBound κ N)) (q : GeneratedDegreeBound κ N)
    (h : ∀ y, (∀ p ∈ I, eval y p = 0) → eval y q = 0) : q ∈ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
  intro y hy
  simp only [mem_zeroLocus_iff, coe_aeval_eq_eval] at hy
  simpa [coe_aeval_eq_eval] using h y hy

theorem is_rel_prime_of_common_zero (A B : GeneratedDegreeBound κ 1) (h : ∀ y, eval y A = 0 → eval y B = 0 → y = 0) :
    IsRelPrime A B := by
  have hx : ∀ i : Fin 2, ∃ m : ℕ, (X i : GeneratedDegreeBound κ 1) ^ m ∈ Ideal.span {A, B} := by
    intro i
    refine mem_radical_of_vanishes (Ideal.span {A, B}) (X i) (fun y hy => ?_)
    have h0 := h y (hy A (Ideal.subset_span (by simp))) (hy B (Ideal.subset_span (by simp)))
    simp [h0]
  obtain ⟨m0, h0⟩ := hx 0
  obtain ⟨m1, h1⟩ := hx 1
  have hr : IsRelPrime ((X 0 : GeneratedDegreeBound κ 1) ^ m0) ((X 1 : GeneratedDegreeBound κ 1) ^ m1) := by
    apply IsRelPrime.pow
    rw [(X_prime (i := (0 : Fin 2)) (R := κ)).irreducible.isRelPrime_iff_not_dvd]
    rintro ⟨c, hc⟩
    have := congrArg (eval ![0, 1]) hc
    simp at this
  intro d hA hB
  have hd : ∀ x ∈ Ideal.span {A, B}, d ∣ x := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    exact dvd_add (dvd_mul_of_dvd_right hA a) (dvd_mul_of_dvd_right hB b)
  exact hr (hd _ h0) (hd _ h1)

theorem exists_nonzero_root_of_eval_zero (B : GeneratedDegreeBound κ 1) (h0 : eval 0 B = 0) : ∃ z, z ≠ 0 ∧ eval z B = 0 := by
  by_contra eva_108
  have hr := is_rel_prime_of_common_zero B B (fun y hy _ => by
    by_contra hy0
    exact eva_108 ⟨y, hy0, hy⟩)
  have hu : IsUnit B := hr dvd_rfl dvd_rfl
  have := hu.map (eval (0 : Fin 2 → κ))
  rw [h0] at this
  exact not_isUnit_zero this

theorem prime_linear_form {N : ℕ} (n : Fin (N + 1) → κ) (hn : n ≠ 0) : Prime (polynomial_expression_bound_map_of_monomials n) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  set r : GeneratedDegreeBound κ N := ∑ i, C (if i = j then 0 else n i) * X i with hr
  have hl : polynomial_expression_bound_map_of_monomials n = C (n j) * X j + r := by
    have : ∀ i, C (n i) * X i - C (if i = j then 0 else n i) * X i =
        if i = j then C (n j) * (X j : GeneratedDegreeBound κ N) else 0 := by
      intro i; split_ifs with h <;> simp [h]
    rw [← sub_eq_iff_eq_add]
    simp only [polynomial_expression_bound_map_of_monomials, r, ← Finset.sum_sub_distrib, this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let ψ : GeneratedDegreeBound κ N →ₐ[κ] GeneratedDegreeBound κ N := aeval (fun i => if i = j then C (n j) * X j + r else X i)
  let φ : GeneratedDegreeBound κ N →ₐ[κ] GeneratedDegreeBound κ N := aeval (fun i => if i = j then C (n j)⁻¹ * (X j - r) else X i)
  have h_loc_4689 : ψ r = r := by
    simp only [ψ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have h_loc_7355 : φ r = r := by
    simp only [φ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have hinv : C (n j)⁻¹ * C (n j) = (1 : GeneratedDegreeBound κ N) := by rw [← C_mul, inv_mul_cancel₀ hj, C_1]
  have h1 : ψ.comp φ = AlgHom.id κ (GeneratedDegreeBound κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e1, map_mul, map_sub, e2, h_loc_4689, AlgHom.id_apply]
      have : ψ (C (n i)⁻¹) = C (n i)⁻¹ := by simp [ψ]
      rw [this, add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
    · simp [φ, ψ, h]
  have h2 : φ.comp ψ = AlgHom.id κ (GeneratedDegreeBound κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e2, map_add, map_mul, e1, h_loc_7355, AlgHom.id_apply]
      have : φ (C (n i)) = C (n i) := by simp [φ]
      rw [this, ← mul_assoc, mul_comm (C (n i)) (C (n i)⁻¹), hinv, one_mul, sub_add_cancel]
    · simp [φ, ψ, h]
  let e : GeneratedDegreeBound κ N ≃ₐ[κ] GeneratedDegreeBound κ N := AlgEquiv.ofAlgHom ψ φ h1 h2
  have he : e (X j) = polynomial_expression_bound_map_of_monomials n := by
    rw [hl]; simp [e, ψ]
  rw [← he]
  exact (MulEquiv.prime_iff (e : GeneratedDegreeBound κ N ≃* GeneratedDegreeBound κ N)).mpr X_prime

theorem exists_branched_fibers_and_pullback : analytic_continuation_condition_1 κ := by
  refine ⟨is_rel_prime_of_common_zero, fun n hn => ⟨prime_linear_form n hn, fun A => ⟨?_, ?_⟩⟩⟩
  · intro h_ne_zero_861
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    let x0 : GeneratedDegreeBound κ 1 := C (n j)⁻¹ * -(∑ t : Fin 2, C (n (j.succAbove t)) * X t)
    let g : Fin 3 → GeneratedDegreeBound κ 1 := Fin.insertNth j x0 (fun t => X t)
    have hb : ∀ z, eval z (bind₁ g A) = eval (fun i => eval z (g i)) A := fun z => by
      simpa [coe_aeval_eq_eval] using aeval_bind₁ z g A
    have hg : ∀ z : Fin 2 → κ, (fun i => eval z (g i)) = Fin.insertNth j (eval z x0) z := by
      intro z; funext i
      refine Fin.succAboveCases j ?_ ?_ i <;> simp [g]
    have hl : ∀ z, eval (Fin.insertNth j (eval z x0) z) (polynomial_expression_bound_map_of_monomials n) = 0 := by
      intro z
      simp only [polynomial_expression_bound_map_of_monomials, map_sum, map_mul, eval_C, eval_X]
      rw [Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, x0, map_mul, map_neg,
        map_sum, eval_C, eval_X]
      rw [← mul_assoc, mul_inv_cancel₀ hj, one_mul, neg_add_cancel]
    have h_ne_zero_63 : eval (0 : Fin 2 → κ) x0 = 0 := by simp [x0]
    obtain ⟨z, hz, h_mem_1702⟩ := exists_nonzero_root_of_eval_zero (bind₁ g A) (by
      rw [hb, hg, h_ne_zero_63]
      have : Fin.insertNth (α := fun _ => κ) j 0 0 = 0 := by
        funext i; refine Fin.succAboveCases j ?_ ?_ i <;> simp
      rw [this, h_ne_zero_861])
    refine ⟨Fin.insertNth j (eval z x0) z, ?_, hl z, ?_⟩
    · intro h; apply hz; funext t
      have := congrFun h (j.succAbove t)
      simpa using this
    · rw [← hg, ← hb, h_mem_1702]
  · intro p s hn' hA
    subst hn'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    have hprime := prime_linear_form _ hn
    have hI : (Ideal.span {polynomial_expression_bound_map_of_monomials (crossProduct p s)}).IsPrime :=
      (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    have hmem : A ∈ (Ideal.span {polynomial_expression_bound_map_of_monomials (crossProduct p s)}).radical := by
      refine mem_radical_of_vanishes _ A (fun y hy => ?_)
      have hy0 : eval y (polynomial_expression_bound_map_of_monomials (crossProduct p s)) = 0 := hy _ (Ideal.subset_span rfl)
      simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_succ, cross_apply] at hy0
      have hc : ∀ i, (crossProduct p s) j * y i =
          (crossProduct y s) j * p i + (crossProduct p y) j * s i := by
        intro i
        simp only [cross_apply]
        fin_cases i <;> fin_cases j <;> simp <;>
          first | linear_combination hy0 | linear_combination -hy0 | ring
      have key : y = ((crossProduct p s j)⁻¹ * (crossProduct y s) j) • p +
          ((crossProduct p s j)⁻¹ * (crossProduct p y) j) • s := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc, mul_assoc, ← mul_add, ← hc i, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
      rw [key]
      exact hA _ _
    rw [hI.radical] at hmem
    exact Ideal.mem_span_singleton.mp hmem
theorem exists_pow_mem_span_three (A B D : GeneratedDegreeBound κ 2) (h : polynomial_triple_condition A B D) (p : GeneratedDegreeBound κ 2) (hp : eval 0 p = 0) :
    ∃ m, p ^ m ∈ Ideal.span {A, B, D} := by
  have : p ∈ (Ideal.span {A, B, D}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hA := hx A (Ideal.subset_span (by simp))
    have hB := hx B (Ideal.subset_span (by simp))
    have hD := hx D (Ideal.subset_span (by simp))
    have e : ∀ q : GeneratedDegreeBound κ 2, aeval x q = eval x q := fun q => rfl
    rw [e] at hA hB hD ⊢
    rw [h x hA hB hD, hp]
  exact this

theorem eval_zero_of_positive_degree {σ : Type} (A : MvPolynomial σ κ) (hA : CommonFormallyEtaleHypersurfaceChart A) (h : 0 < A.totalDegree) :
    eval 0 A = 0 := by
  rw [eval_zero, constantCoeff_eq]
  exact hA.2.coeff_eq_zero (d := 0) (by simp; omega)

theorem homogeneous_triple_ideal_criterion (A B D : GeneratedDegreeBound κ 2) (hA : A.IsHomogeneous A.totalDegree) (hB : B.IsHomogeneous B.totalDegree)
    (hD : D.IsHomogeneous D.totalDegree) (ha : 0 < A.totalDegree) (hb : 0 < B.totalDegree)
    (hd : 0 < D.totalDegree) (h : polynomial_triple_condition A B D) :
    {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}.Finite := by
  let f : E291425.DifferentialLieComparison κ 2 :=
    { F := ![A ^ (B.totalDegree * D.totalDegree), B ^ (A.totalDegree * D.totalDegree),
        D ^ (A.totalDegree * B.totalDegree)]
      d := A.totalDegree * B.totalDegree * D.totalDegree
      d_pos := by positivity
      hom := by
        intro i
        fin_cases i
        · show (A ^ (B.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            A.totalDegree * (B.totalDegree * D.totalDegree) by ring]
          exact hA.pow _
        · show (B ^ (A.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            B.totalDegree * (A.totalDegree * D.totalDegree) by ring]
          exact hB.pow _
        · show (D ^ (A.totalDegree * B.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            D.totalDegree * (A.totalDegree * B.totalDegree) by ring]
          exact hD.pow _
      common_zero_eq_zero := by
        intro y hy
        have h0 := hy 0
        have h1 := hy 1
        have h2 := hy 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, map_pow,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
        exact h y (pow_eq_zero_iff (by positivity) |>.1 h0) (pow_eq_zero_iff (by positivity) |>.1 h1)
          (pow_eq_zero_iff (by positivity) |>.1 h2) }
  have key : ∀ i : Fin 3, ∃ q : Polynomial κ, q ≠ 0 ∧
      ∀ y ∈ {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}, q.IsRoot (y i) := by
    intro i
    obtain ⟨p, projection_intertwines_matrix, hp⟩ := f.pull_is_integral (X i)
    refine ⟨p.map (eval ![0, 0, 1]), (projection_intertwines_matrix.map _).ne_zero, ?_⟩
    intro y hy
    have hc : (eval y).comp f.pull.toRingHom = eval ![0, 0, 1] := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [E291425.DifferentialLieComparison.pull]
      · intro j
        fin_cases j <;>
          simp [E291425.DifferentialLieComparison.pull, f, hy.1, hy.2.1, hy.2.2, zero_pow (Nat.mul_pos hb hd).ne',
            zero_pow (Nat.mul_pos ha hd).ne']
    have := congrArg (eval y) hp
    rw [Polynomial.hom_eval₂, map_zero, hc] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simpa using this
  choose q tan_101 hq using key
  refine (Set.Finite.pi' (t := fun i => {z | (q i).IsRoot z})
    fun i => Polynomial.finite_setOfPred_isRoot (tan_101 i)).subset ?_
  intro y hy i
  exact hq i y hy


theorem bind_variables_left_inverse (c0 c1 : κ) (q : GeneratedDegreeBound κ 1) :
    bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) (bind₁ (![X 0, X 1] : Fin 2 → GeneratedDegreeBound κ 2) q) = q := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) ((![X 0, X 1] : Fin 2 → GeneratedDegreeBound κ 2) i))
      = X := by
    funext i
    fin_cases i <;> simp
  rw [e, bind₁_X_left]
  rfl

theorem linear_form_dvd_sub_restriction (c0 c1 : κ) (x : GeneratedDegreeBound κ 2) :
    X 2 + C c0 * X 0 + C c1 * X 1 ∣ x - bind₁ (![X 0, X 1] : Fin 2 → GeneratedDegreeBound κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) x) := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (_ + _) = (p - bind₁ (![X 0, X 1] : Fin 2 → GeneratedDegreeBound κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) p)) + (q - bind₁ (![X 0, X 1] : Fin 2 → GeneratedDegreeBound κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) q)) by ring]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hn : X 2 + C c0 * X 0 + C c1 * X 1 ∣ X n - bind₁ (![X 0, X 1] : Fin 2 → GeneratedDegreeBound κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) (X n)) := by
      fin_cases n
      · simp
      · simp
      · simp only [bind₁_X_right]
        refine ⟨1, ?_⟩
        simp
        ring
    rw [map_mul, map_mul]
    rw [show p * X n - _ * _ = (p - bind₁ (![X 0, X 1] : Fin 2 → GeneratedDegreeBound κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) p)) * X n + bind₁ (![X 0, X 1] : Fin 2 → GeneratedDegreeBound κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) p) * (X n - bind₁ (![X 0, X 1] : Fin 2 → GeneratedDegreeBound κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) (X n))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hn _)

theorem eval_bind_plane (c0 c1 : κ) (A : GeneratedDegreeBound κ 2) (y : Fin 2 → κ) :
    eval y (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) A) =
      eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] A := by
  have h1 : ∀ q : GeneratedDegreeBound κ 1, eval y q = aeval y q := fun q => rfl
  have h2 : ∀ q : GeneratedDegreeBound κ 2, eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q = aeval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q :=
    fun q => rfl
  rw [h1, h2, aeval_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

theorem cancel_linear_form_mod_ideal (hL : analytic_continuation_condition_1 κ) (A B : GeneratedDegreeBound κ 2) (c0 c1 : κ) (hB0 : eval 0 B = 0)
    (h : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0) (u : GeneratedDegreeBound κ 2)
    (hu : (X 2 + C c0 * X 0 + C c1 * X 1) * u ∈ Ideal.span {A, B}) : u ∈ Ideal.span {A, B} := by
  have h_loc_2874 := bind_variables_left_inverse c0 c1
  have hcong := linear_form_dvd_sub_restriction c0 c1
  have h_loc_18561 := eval_bind_plane c0 c1
  have h_le_5360 : bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1) (X 2 + C c0 * X 0 + C c1 * X 1) = 0 := by
    simp
  have hlo_200 : (X 2 + C c0 * X 0 + C c1 * X 1 : GeneratedDegreeBound κ 2) ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp at this
  generalize hρ : (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → GeneratedDegreeBound κ 1)) = ρ at h_loc_2874 hcong h_loc_18561 h_le_5360
  generalize hσ : (bind₁ (![X 0, X 1] : Fin 2 → GeneratedDegreeBound κ 2)) = σ at h_loc_2874 hcong
  generalize hl : (X 2 + C c0 * X 0 + C c1 * X 1 : GeneratedDegreeBound κ 2) = l at hcong h_le_5360 hlo_200 hu
  have exists_det_difference_representation : ∀ x, ρ x = 0 → l ∣ x := fun x hx => by
    have := hcong x
    rwa [hx, map_zero, sub_zero] at this
  have hcop : IsRelPrime (ρ A) (ρ B) := by
    apply hL.1
    intro y hyA h_mem_824
    rw [h_loc_18561] at hyA h_mem_824
    have := h _ hyA h_mem_824 (by simp)
    funext i
    fin_cases i
    · simpa using congrFun this 0
    · simpa using congrFun this 1
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 hu
  have e1 : ρ α * ρ A + ρ β * ρ B = 0 := by
    have := congrArg ρ hαβ
    rw [map_add, map_mul, map_mul, map_mul, h_le_5360, zero_mul] at this
    exact this
  have hdvd : ρ A ∣ ρ β * ρ B := ⟨-ρ α, by linear_combination e1⟩
  obtain ⟨γ', hγ'⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hβ : ρ (β - σ γ' * A) = 0 := by
    rw [map_sub, map_mul, h_loc_2874, hγ']
    ring
  obtain ⟨h_le_6287, h_le_1699⟩ := exists_det_difference_representation _ hβ
  have hα : ρ (α + σ γ' * B) = 0 := by
    have h3 : ρ (α + σ γ' * B) * ρ A = 0 := by
      have e2 : (α + σ γ' * B) * A = l * u - l * h_le_6287 * B := by linear_combination hαβ - B * h_le_1699
      rw [← map_mul, e2, map_sub, map_mul, map_mul, map_mul, h_le_5360]
      ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exfalso
      rw [h4, isRelPrime_zero_left] at hcop
      have h5 := (hcop.map (eval (0 : Fin 2 → κ))).ne_zero
      apply h5
      rw [h_loc_18561]
      convert hB0 using 3
      funext i
      fin_cases i <;> simp
  obtain ⟨h_loc_8021, hα1⟩ := exists_det_difference_representation _ hα
  have spe_100 : l * u = l * (h_loc_8021 * A + h_le_6287 * B) := by
    linear_combination (-1 : GeneratedDegreeBound κ 2) * hαβ + A * hα1 + B * h_le_1699
  rw [mul_left_cancel₀ hlo_200 spe_100]
  exact Ideal.mem_span_pair.2 ⟨h_loc_8021, h_le_6287, rfl⟩

theorem exists_linear_form_avoiding_finite_set (S : Set (Fin 3 → κ)) (hS : S.Finite) (h0 : (0 : Fin 3 → κ) ∉ S) :
    ∃ c0 c1 : κ, ∀ y ∈ S, y 2 + c0 * y 0 + c1 * y 1 ≠ 0 := by
  have hfin : (⋃ y ∈ S, {t : κ | (Polynomial.C (y 0) * Polynomial.X ^ 2 + Polynomial.C (y 1) * Polynomial.X +
      Polynomial.C (y 2)).IsRoot t}).Finite := by
    refine hS.biUnion fun y hy => Polynomial.finite_setOfPred_isRoot ?_
    intro hp
    have e0 := congrArg (fun p => Polynomial.coeff p 0) hp
    have e1 := congrArg (fun p => Polynomial.coeff p 1) hp
    have e2 := congrArg (fun p => Polynomial.coeff p 2) hp
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] at e0 e1 e2
    have hy0 : y = 0 := by
      funext i
      fin_cases i
      · simpa using e2
      · simpa using e1
      · simpa using e0
    exact h0 (hy0 ▸ hy)
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨t ^ 2, t, fun y hy hz => ht ?_⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨y, hy, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  linear_combination hz

theorem not_algebraic_independent_of_integer_relation : arithmetic_polynomial_of_analytic_continuation κ := by
  unfold arithmetic_polynomial_of_analytic_continuation polynomial_condition_over_number_field
  intro hL A B D u n hA hB hD valuation_test_element h_le_2249 h_le_2598 hN hu
  have core : ∀ v : GeneratedDegreeBound κ 2, D * v ∈ Ideal.span {A, B} → v ∈ Ideal.span {A, B} := by
    intro v wed_100
    have hS := homogeneous_triple_ideal_criterion A B D hA.2 hB.2 hD.2 valuation_test_element h_le_2249 h_le_2598 hN
    obtain ⟨c0, c1, hc⟩ := exists_linear_form_avoiding_finite_set _ hS (by
      intro h0
      rw [Set.mem_ofPred_eq, eval_zero_of_positive_degree D hD h_le_2598] at h0
      exact zero_ne_one h0.2.2)
    have hV : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0 := by
      intro y hyA h_mem_824 uniform_points_of_field_descent
      by_contra hy0
      have hlo_117 : eval y D ≠ 0 := fun h' => hy0 (hN y hyA h_mem_824 h')
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (eval y D)⁻¹ h_le_2598
      apply hc (z • y)
      · refine ⟨?_, ?_, ?_⟩
        · rw [show eval (z • y) A = aeval (z • y) A from rfl, aeval_smul_of_is_homogeneous_3 hA.2 z y,
            show aeval y A = eval y A from rfl, hyA, mul_zero]
        · rw [show eval (z • y) B = aeval (z • y) B from rfl, aeval_smul_of_is_homogeneous_3 hB.2 z y,
            show aeval y B = eval y B from rfl, h_mem_824, mul_zero]
        · rw [show eval (z • y) D = aeval (z • y) D from rfl, aeval_smul_of_is_homogeneous_3 hD.2 z y,
            show aeval y D = eval y D from rfl, hz, inv_mul_cancel₀ hlo_117]
      · simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination z * uniform_points_of_field_descent
    obtain ⟨m, hm⟩ := exists_pow_mem_span_three A B D hN (X 2 + C c0 * X 0 + C c1 * X 1) (by simp)
    have hlm : (X 2 + C c0 * X 0 + C c1 * X 1) ^ m * v ∈ Ideal.span {A, B} := by
      obtain ⟨a, w, hw, hwe⟩ := Ideal.mem_span_insert.1 hm
      obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hw
      rw [hwe, ← hbc]
      have e : (a * A + (b * B + c * D)) * v = (a * v) * A + (b * v) * B + c * (D * v) := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.mul_mem_left _ _ wed_100)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have iter : ∀ k (w : GeneratedDegreeBound κ 2), (X 2 + C c0 * X 0 + C c1 * X 1) ^ k * w ∈ Ideal.span {A, B} →
        w ∈ Ideal.span {A, B} := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih =>
        intro w hw
        apply cancel_linear_form_mod_ideal hL A B c0 c1 (eval_zero_of_positive_degree B hB h_le_2249) hV
        apply ih
        rw [← mul_assoc, ← pow_succ]
        exact hw
    exact iter m v hlm
  induction n generalizing u with
  | zero => simpa using hu
  | succ n ih => exact core u (ih (D * u) (by rw [← mul_assoc, ← pow_succ]; exact hu))
theorem parameter_pow_dvd_derivative_matrix (hcop : prime_dvd_pull_iff_prime_dvd κ) {N : ℕ} (g : E291425.DifferentialLieComparison κ N) (q : GeneratedDegreeBound κ N) (hq : Prime q) (h : bou_100 g q) :
    q ^ (g.d - 1) ∣ g.exists_section_derivative_matrix := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨q', hq', h_loc_10235⟩ := hcop N g q hq
  have hd := g.d_pos
  have h1 : q ∣ g.pull q := by
    rw [hc]
    exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  have h2 : q' ∣ q := (h_loc_10235 q).1 h1
  obtain ⟨i0, mul_vec_mem_kernel⟩ := not_dvd_partial_derivative hq' hq.squarefree h2
  have h3 : ¬ q ∣ g.pull (pderiv i0 q) := fun h' => mul_vec_mem_kernel ((h_loc_10235 _).1 h')
  set J : Matrix (Fin (N + 1)) (Fin (N + 1)) (GeneratedDegreeBound κ N) := Matrix.of fun i j => pderiv j (g.F i) with blo_104
  set w : Fin (N + 1) → GeneratedDegreeBound κ N := fun i => g.pull (pderiv i q) with hw
  clear_value J w
  have h4 : ∀ j, (Matrix.vecMul w J) j = q ^ (g.d - 1) * (C c * ((g.d : GeneratedDegreeBound κ N) * pderiv j q)) := by
    intro j
    have h5 := g.pderiv_pull_eq_sum q j
    rw [hc, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, smul_zero, add_zero] at h5
    simp only [Matrix.vecMul, dotProduct, blo_104, hw, Matrix.of_apply]
    rw [← h5, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have abv_100 : J.det • w = Matrix.vecMul (Matrix.vecMul w J) J.adjugate := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have h7 : q ^ (g.d - 1) ∣ J.det * w i0 := by
    have h_loc_9582 := congrFun abv_100 i0
    rw [Pi.smul_apply, smul_eq_mul] at h_loc_9582
    have h_loc_102 : (Matrix.vecMul (Matrix.vecMul w J) J.adjugate) i0 =
        ∑ j, (Matrix.vecMul w J) j * J.adjugate j i0 := rfl
    rw [h_loc_9582, h_loc_102]
    simp only [h4]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (dvd_mul_right _ _) _
  rw [hw, blo_104] at h7
  exact hq.pow_dvd_of_dvd_mul_right _ h3 h7

theorem bounded_parameter_set_pow_mul {N : ℕ} (f : E291425.DifferentialLieComparison κ N) (q : GeneratedDegreeBound κ N) (l n : ℕ) (h : bou_100 (f.pow l) q) :
    bou_100 (f.pow (l * n)) q := by
  induction n with
  | zero => exact ⟨1, by rw [Nat.mul_zero, DifferentialLieComparison.pull_pow_zero, DifferentialLieComparison.iterate_degree, _root_.pow_zero, _root_.pow_one, C_1, one_mul]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := ih
    refine ⟨c * c' ^ (f.pow l).d, ?_⟩
    have hC : (f.pow (l * n)).pull (C c) = C c := bind₁_C_right _ _
    rw [Nat.mul_succ, DifferentialLieComparison.iterate_add_1, DifferentialLieComparison.pull_comp, hc, map_mul, map_pow, hc', DifferentialLieComparison.comparison_degree_mul, hC,
      mul_pow, ← pow_mul, map_mul, C_pow]
    ring

theorem exists_automorphy_operator : arithmetic_degree_condition_8 κ := by
  intro hcop N f hd
  refine ⟨fun q hq h => parameter_pow_dvd_derivative_matrix hcop f q hq h, fun q l n h => bounded_parameter_set_pow_mul f q l n h,
    fun s hs hs' => ?_⟩
  classical
  let lq : GeneratedDegreeBound κ N → ℕ := fun q => if h : ∃ l, 0 < l ∧ bou_100 (f.pow l) q then Classical.choose h else 1
  have hlq : ∀ q ∈ s, 0 < lq q ∧ bou_100 (f.pow (lq q)) q := fun q hq => by
    have h := (hs q hq).2.2
    simp only [lq, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hfix : ∀ q ∈ s, bou_100 (f.pow (∏ q ∈ s, lq q)) q := fun q hq => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem lq hq
    rw [hm]
    exact bounded_parameter_set_pow_mul f q _ m (hlq q hq).2
  have h_lt_325 : 0 < ∏ q ∈ s, lq q := Finset.prod_pos fun q hq => (hlq q hq).1
  generalize ∏ q ∈ s, lq q = L at hfix h_lt_325
  have hgd : 2 ≤ (f.pow L).d := by
    rw [DifferentialLieComparison.iterate_degree]
    exact hd.trans (Nat.le_self_pow (by omega) _)
  generalize f.pow L = g at hfix hgd
  have hdvd : ∏ q ∈ s, q ^ (g.d - 1) ∣ g.exists_section_derivative_matrix := by
    refine Finset.prod_dvd_of_isRelPrime (fun q hq q' hq' eva_108 => ?_)
      fun q hq => parameter_pow_dvd_derivative_matrix hcop g q (hs q hq).1 (hfix q hq)
    have hr : IsRelPrime q q' := (hs q hq).1.irreducible.isRelPrime_iff_not_dvd.2 fun h_loc_17015 =>
      eva_108 (hs' q hq q' hq' (((hs q hq).1.dvd_prime_iff_associated (hs q' hq').1).1 h_loc_17015))
    exact hr.pow
  have complex_function_pairing : ∀ q ∈ s, (q ^ (g.d - 1)).IsHomogeneous ((g.d - 1) * q.totalDegree) := fun q hq =>
    mul_comm (q.totalDegree) (g.d - 1) ▸ (hs q hq).2.1.2.pow (g.d - 1)
  have h_loc_4152 := IsHomogeneous.prod s (fun q => q ^ (g.d - 1)) (fun q => (g.d - 1) * q.totalDegree) complex_function_pairing
  have eva_108 : ∏ q ∈ s, q ^ (g.d - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (hs q hq).1.ne_zero
  have h1 := h_loc_4152.totalDegree eva_108
  have h2 := totalDegree_le_of_dvd_of_isDomain hdvd g.section_derivative_matrix_ne_zero
  have h3 := g.section_derivative_matrix_homogeneous.totalDegree g.section_derivative_matrix_ne_zero
  rw [h1, h3, ← Finset.mul_sum] at h2
  rw [mul_comm (N + 1) (g.d - 1)] at h2
  exact Nat.le_of_mul_le_mul_left h2 (show 0 < g.d - 1 by omega)
noncomputable def trilinear_contraction (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) : κ :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem pderiv_comm (i j : Fin 3) (p : GeneratedDegreeBound κ 2) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    rw [hp]
    simp only [Pi.single_apply]
    split_ifs <;> simp <;> ring

theorem sum_mul_eval_pderiv (φ : GeneratedDegreeBound κ 2) (n : ℕ) (h : φ.IsHomogeneous n) (y : Fin 3 → κ) :
    ∑ i : Fin 3, y i * eval y (pderiv i φ) = n * eval y φ := by
  have := congrArg (eval y) h.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using this

theorem eval_homogeneous_zero_eq_eval_zero (φ : GeneratedDegreeBound κ 2) (h : φ.IsHomogeneous 0) (y : Fin 3 → κ) :
    eval y φ = eval 0 φ := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h]; simp

theorem eval_polar_eq_half_trilinear_contraction (q : GeneratedDegreeBound κ 2) (hq : q.IsHomogeneous 3) :
    ∃ t : Fin 3 → Fin 3 → Fin 3 → κ, (∀ y, eval y q = trilinear_contraction t y y y / 6) ∧
      ∀ v y, eval y (cont_diff_and_polynomial_of_linear_generators v q) = trilinear_contraction t y y v / 2 := by
  set t : Fin 3 → Fin 3 → Fin 3 → κ := fun i j k => eval 0 (pderiv k (pderiv j (pderiv i q))) with ht
  have h_loc_9940 : ∀ i j k, t i j k = t j i k := by
    intro i j k; simp only [ht, pderiv_comm i j q]
  have h_loc_19026 : ∀ i j k, t i j k = t i k j := by
    intro i j k; simp only [ht, pderiv_comm j k (pderiv i q)]
  have h2 : ∀ i, (pderiv i q).IsHomogeneous 2 := fun i => hq.pderiv
  have h1 : ∀ i j, (pderiv j (pderiv i q)).IsHomogeneous 1 := fun i j => (h2 i).pderiv
  have h0 : ∀ i j k, (pderiv k (pderiv j (pderiv i q))).IsHomogeneous 0 := fun i j k => (h1 i j).pderiv
  have g1 : ∀ (i j : Fin 3) (y : Fin 3 → κ), eval y (pderiv j (pderiv i q)) = ∑ k : Fin 3, y k * t i j k := by
    intro i j y
    have := sum_mul_eval_pderiv _ 1 (h1 i j) y
    simp only [Nat.cast_one, one_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_homogeneous_zero_eq_eval_zero _ (h0 i j k) y]
  have g2 : ∀ (i : Fin 3) (y : Fin 3 → κ), eval y (pderiv i q) = (∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2 := by
    intro i y
    have := sum_mul_eval_pderiv _ 2 (h2 i) y
    simp only [g1] at this
    rw [this]; push_cast; ring
  have lift_compatibility_of_intertwining : ∀ (y : Fin 3 → κ), eval y q = (∑ i : Fin 3, y i * ((∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2)) / 3 := by
    intro y
    have := sum_mul_eval_pderiv _ 3 hq y
    simp only [g2] at this
    rw [this]; push_cast; ring
  have h_loc_7501 : t 0 1 0 = t 0 0 1 := (h_loc_19026 0 1 0)
  have h_loc_19279 : t 0 2 0 = t 0 0 2 := (h_loc_19026 0 2 0)
  have h_loc_17052 : t 0 2 1 = t 0 1 2 := (h_loc_19026 0 2 1)
  have h_loc_1487 : t 1 0 0 = t 0 0 1 := ((h_loc_9940 1 0 0).trans (h_loc_19026 0 1 0))
  have h_loc_4926 : t 1 0 1 = t 0 1 1 := (h_loc_9940 1 0 1)
  have h_loc_5591 : t 1 0 2 = t 0 1 2 := (h_loc_9940 1 0 2)
  have h_loc_6614 : t 1 1 0 = t 0 1 1 := ((h_loc_19026 1 1 0).trans (h_loc_9940 1 0 1))
  have h_loc_19100 : t 1 2 0 = t 0 1 2 := ((h_loc_19026 1 2 0).trans (h_loc_9940 1 0 2))
  have h_loc_18143 : t 1 2 1 = t 1 1 2 := (h_loc_19026 1 2 1)
  have h_loc_22613 : t 2 0 0 = t 0 0 2 := ((h_loc_9940 2 0 0).trans (h_loc_19026 0 2 0))
  have h_loc_23079 : t 2 0 1 = t 0 1 2 := ((h_loc_9940 2 0 1).trans (h_loc_19026 0 2 1))
  have h_loc_19468 : t 2 0 2 = t 0 2 2 := (h_loc_9940 2 0 2)
  have h_loc_470 : t 2 1 0 = t 0 1 2 := (((h_loc_9940 2 1 0).trans (h_loc_19026 1 2 0)).trans (h_loc_9940 1 0 2))
  have h_loc_23837 : t 2 1 1 = t 1 1 2 := ((h_loc_9940 2 1 1).trans (h_loc_19026 1 2 1))
  have h_loc_22398 : t 2 1 2 = t 1 2 2 := (h_loc_9940 2 1 2)
  have h_loc_1888 : t 2 2 0 = t 0 2 2 := ((h_loc_19026 2 2 0).trans (h_loc_9940 2 0 2))
  have h_loc_71 : t 2 2 1 = t 1 2 2 := ((h_loc_19026 2 2 1).trans (h_loc_9940 2 1 2))
  refine ⟨t, fun y => ?_, fun v y => ?_⟩
  · rw [lift_compatibility_of_intertwining]
    simp only [Fin.sum_univ_three, h_loc_7501, h_loc_19279, h_loc_17052, h_loc_1487, h_loc_4926, h_loc_5591, h_loc_6614, h_loc_19100, h_loc_18143, h_loc_22613, h_loc_23079, h_loc_19468, h_loc_470, h_loc_23837, h_loc_22398, h_loc_1888, h_loc_71]
    unfold trilinear_contraction; ring
  · have : eval y (cont_diff_and_polynomial_of_linear_generators v q) = ∑ i : Fin 3, v i * eval y (pderiv i q) := by
      simp [cont_diff_and_polynomial_of_linear_generators, map_sum]
    rw [this]
    simp only [g2, Fin.sum_univ_three, h_loc_7501, h_loc_19279, h_loc_17052, h_loc_1487, h_loc_4926, h_loc_5591, h_loc_6614, h_loc_19100, h_loc_18143, h_loc_22613, h_loc_23079, h_loc_19468, h_loc_470, h_loc_23837, h_loc_22398, h_loc_1888, h_loc_71]
    unfold trilinear_contraction; ring

theorem solve_scaled_linear_relation (n S R yi definable_formula_forall_of_reindex bi : κ) (h : n ≠ 0) (e : yi * n = S * definable_formula_forall_of_reindex + R * bi) :
    yi = S / n * definable_formula_forall_of_reindex + R / n * bi := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  exact e

theorem exists_linear_combination_of_cross_dot_zero (a b y : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (hy : crossProduct a b ⬝ᵥ y = 0) : ∃ s r : κ, y = s • a + r • b := by
  rw [cross_apply] at hab hy
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
  have eva_108 : a 1 * b 2 - a 2 * b 1 ≠ 0 ∨ a 2 * b 0 - a 0 * b 2 ≠ 0 ∨ a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  rcases eva_108 with h | h | h
  · have h0 := solve_scaled_linear_relation (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 0) (a 0) (b 0) h
      (by linear_combination hy)
    have h1 := solve_scaled_linear_relation (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := solve_scaled_linear_relation (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 1 * b 2 - y 2 * b 1) / (a 1 * b 2 - a 2 * b 1), (a 1 * y 2 - a 2 * y 1) / (a 1 * b 2 - a 2 * b 1), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := solve_scaled_linear_relation (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := solve_scaled_linear_relation (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 1) (a 1) (b 1) h
      (by linear_combination hy)
    have h2 := solve_scaled_linear_relation (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 2 * b 0 - y 0 * b 2) / (a 2 * b 0 - a 0 * b 2), (a 2 * y 0 - a 0 * y 2) / (a 2 * b 0 - a 0 * b 2), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := solve_scaled_linear_relation (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := solve_scaled_linear_relation (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := solve_scaled_linear_relation (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 2) (a 2) (b 2) h
      (by linear_combination hy)
    refine ⟨(y 0 * b 1 - y 1 * b 0) / (a 0 * b 1 - a 1 * b 0), (a 0 * y 1 - a 1 * y 0) / (a 0 * b 1 - a 1 * b 0), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2

theorem trilinear_contraction_smul_pair (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    trilinear_contraction t (c • y) (c • y) z = c ^ 2 * trilinear_contraction t y y z := by
  unfold trilinear_contraction; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem trilinear_contraction_smul_right (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    trilinear_contraction t y y (c • z) = c * trilinear_contraction t y y z := by
  unfold trilinear_contraction; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem trilinear_contraction_expand_right (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ) :
    trilinear_contraction t y y u = u 0 * trilinear_contraction t y y ![1, 0, 0] + u 1 * trilinear_contraction t y y ![0, 1, 0]
      + u 2 * trilinear_contraction t y y ![0, 0, 1] := by
  simp [trilinear_contraction]; ring

theorem trilinear_contraction_quadratic (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    trilinear_contraction t y y ![1, x, x ^ 2] = trilinear_contraction t y y ![1, 0, 0] + trilinear_contraction t y y ![0, 1, 0] * x
      + trilinear_contraction t y y ![0, 0, 1] * x ^ 2 := by
  simp [trilinear_contraction]; ring

theorem trilinear_cubic_expansion (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (s r : κ) :
    trilinear_contraction t (s • a + r • b) (s • a + r • b) (s • a + r • b) =
      s ^ 3 * trilinear_contraction t a a a + s ^ 2 * r * (3 * trilinear_contraction t a a b)
        + s * r ^ 2 * (3 * trilinear_contraction t a b b) + r ^ 3 * trilinear_contraction t b b b := by
  unfold trilinear_contraction; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

noncomputable def trilinear_line_polynomial (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (trilinear_contraction t a a a) * Polynomial.X ^ 3
    + Polynomial.C (3 * trilinear_contraction t a a b) * Polynomial.X ^ 2
    + Polynomial.C (3 * trilinear_contraction t a b b) * Polynomial.X + Polynomial.C (trilinear_contraction t b b b)

noncomputable def trilinear_curve_polynomial (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (trilinear_contraction t y y ![1, 0, 0]) + Polynomial.C (trilinear_contraction t y y ![0, 1, 0]) * Polynomial.X
    + Polynomial.C (trilinear_contraction t y y ![0, 0, 1]) * Polynomial.X ^ 2

theorem eval_trilinear_line (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (trilinear_line_polynomial t a b) =
      trilinear_contraction t (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) := by
  rw [trilinear_cubic_expansion]
  simp only [trilinear_line_polynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

theorem eval_trilinear_curve (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (trilinear_curve_polynomial t y) = trilinear_contraction t y y ![1, x, x ^ 2] := by
  rw [trilinear_contraction_quadratic]
  simp only [trilinear_curve_polynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]

theorem contraction_polynomial_ne_zero (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ)
    (hu : trilinear_contraction t y y u ≠ 0) : trilinear_curve_polynomial t y ≠ 0 := by
  intro h0
  apply hu
  have e0 := eval_trilinear_curve t y 0
  have e1 := eval_trilinear_curve t y 1
  have e2 := eval_trilinear_curve t y (-1)
  rw [h0, Polynomial.eval_zero, trilinear_contraction_quadratic] at e0 e1 e2
  rw [trilinear_contraction_expand_right]
  have h_loc_23187 : trilinear_contraction t y y ![1, 0, 0] = 0 := by linear_combination -e0
  have h_loc_21736 : trilinear_contraction t y y ![0, 1, 0] = 0 := by linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2
  have h2' : trilinear_contraction t y y ![0, 0, 1] = 0 := by
    linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
  rw [h_loc_23187, h_loc_21736, h2']; ring

theorem trilinear_restriction_nonvanishing (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (mat_106 : ∃ s r : κ, trilinear_contraction t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (eval2_smul_of_is_homogeneous : ∀ s r : κ, s • a + r • b ≠ 0 →
      trilinear_contraction t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      ∃ u, trilinear_contraction t (s • a + r • b) (s • a + r • b) u ≠ 0) :
    ∃ w : Fin 3 → κ, ∀ s r : κ,
      trilinear_contraction t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      trilinear_contraction t (s • a + r • b) (s • a + r • b) w = 0 → s • a + r • b = 0 := by
  classical
  have hf : trilinear_line_polynomial t a b ≠ 0 := by
    intro h0
    obtain ⟨s, r, hsr⟩ := mat_106
    apply hsr
    have e0 := eval_trilinear_line t a b 0
    have e1 := eval_trilinear_line t a b 1
    have e2 := eval_trilinear_line t a b (-1)
    have spe_100 := eval_trilinear_line t a b 2
    rw [h0, Polynomial.eval_zero, trilinear_cubic_expansion] at e0 e1 e2 spe_100
    have hc0 : trilinear_contraction t b b b = 0 := by linear_combination -e0
    have nor_101 : 3 * trilinear_contraction t a a b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
    have hc3 : trilinear_contraction t a a a = 0 := by
      linear_combination (-1/6 : κ) * spe_100 + (1/2 : κ) * e1 + (1/6 : κ) * e2 + (-1/2 : κ) * e0
    have hc1 : 3 * trilinear_contraction t a b b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2 - hc3
    rw [trilinear_cubic_expansion]
    linear_combination s ^ 3 * hc3 + s ^ 2 * r * nor_101 + s * r ^ 2 * hc1 + r ^ 3 * hc0
  let mixed_anticommutator_eq_scaled_delta : Fin 3 → κ := (1 : κ) • a + (0 : κ) • b
  let S : Finset κ := ((trilinear_line_polynomial t a b).roots.toFinset.biUnion
      fun σ => (trilinear_curve_polynomial t (σ • a + (1 : κ) • b)).roots.toFinset) ∪
    (trilinear_curve_polynomial t mixed_anticommutator_eq_scaled_delta).roots.toFinset
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
  refine ⟨![1, x, x ^ 2], ?_⟩
  intro s r hF hT
  by_contra hy
  by_cases hr : r = 0
  · subst hr
    have hy1 : s • a + (0 : κ) • b = s • mixed_anticommutator_eq_scaled_delta := by ext i; simp [mixed_anticommutator_eq_scaled_delta]
    rw [hy1] at hF hT hy
    have hs : s ≠ 0 := by rintro rfl; exact hy (zero_smul _ _)
    have h_ne_zero_435 : mixed_anticommutator_eq_scaled_delta ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [trilinear_contraction_smul_pair, trilinear_contraction_smul_right] at hF
    rw [trilinear_contraction_smul_pair] at hT
    have dimension_eq : trilinear_contraction t mixed_anticommutator_eq_scaled_delta mixed_anticommutator_eq_scaled_delta mixed_anticommutator_eq_scaled_delta = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hs
        · exact h'
    have pol_110 : trilinear_contraction t mixed_anticommutator_eq_scaled_delta mixed_anticommutator_eq_scaled_delta ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · exact h
    obtain ⟨u, hu⟩ := eval2_smul_of_is_homogeneous 1 0 h_ne_zero_435 dimension_eq
    have hg := contraction_polynomial_ne_zero t mixed_anticommutator_eq_scaled_delta u hu
    apply hx
    refine Finset.mem_union_right _ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, eval_trilinear_curve]
    exact pol_110
  · set σ := s / r
    have hy2 : s • a + r • b = r • (σ • a + (1 : κ) • b) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, σ]; field_simp
    rw [hy2] at hF hT hy
    have h_loc_13211 : σ • a + (1 : κ) • b ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [trilinear_contraction_smul_pair, trilinear_contraction_smul_right] at hF
    rw [trilinear_contraction_smul_pair] at hT
    have dimension_eq : trilinear_contraction t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hr
        · exact h'
    have pol_110 : trilinear_contraction t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · exact h
    obtain ⟨u, hu⟩ := eval2_smul_of_is_homogeneous σ 1 h_loc_13211 dimension_eq
    have hg := contraction_polynomial_ne_zero t _ u hu
    apply hx
    refine Finset.mem_union_left _ ?_
    rw [Finset.mem_biUnion]
    refine ⟨σ, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, eval_trilinear_line]
      exact dimension_eq
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, eval_trilinear_curve]
      exact pol_110

noncomputable def trilinear_contraction_1 (R : Type) [CommRing R] (t : Fin 3 → Fin 3 → Fin 3 → R)
    (a b c : Fin 3 → R) : R :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem map_trilinear_relation (R S : Type) [CommRing R] [CommRing S] (f : R →+* S)
    (t : Fin 3 → Fin 3 → Fin 3 → R) (a b c : Fin 3 → R) :
    f (trilinear_contraction_1 R t a b c) = trilinear_contraction_1 S (fun i j k => f (t i j k))
      (fun i => f (a i)) (fun i => f (b i)) (fun i => f (c i)) := by
  unfold trilinear_contraction_1
  simp only [map_add, map_mul]

theorem sum_basis_trilinear (t : Fin 3 → Fin 3 → Fin 3 → κ) (v x y : Fin 3 → κ) :
    ∑ j, trilinear_contraction t (fun i => if i = j then 1 else 0) x y * v j = trilinear_contraction t v x y := by
  simp only [trilinear_contraction, Fin.sum_univ_three]
  simp
  ring

noncomputable def trilinear_polynomial_matrix (t : Fin 3 → Fin 3 → Fin 3 → κ) (b : Fin 3 → κ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) κ) :=
  Matrix.of ![fun j => trilinear_contraction_1 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => X i),
    fun j => trilinear_contraction_1 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => C (b i)),
    fun j => trilinear_contraction_1 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => C (b i)) (fun i => C (b i))]

theorem trilinear_contraction_basis_expansion (t : Fin 3 → Fin 3 → Fin 3 → κ) (b a : Fin 3 → κ) :
    (eval a).mapMatrix (trilinear_polynomial_matrix t b) = Matrix.of ![
      fun j => trilinear_contraction t (fun i => if i = j then 1 else 0) a a,
      fun j => trilinear_contraction t (fun i => if i = j then 1 else 0) a b,
      fun j => trilinear_contraction t (fun i => if i = j then 1 else 0) b b] := by
  ext r j
  fin_cases r <;>
  · simp only [trilinear_polynomial_matrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      map_trilinear_relation, eval_C, eval_X, apply_ite, map_one, map_zero, Fin.reduceFinMk,
      Matrix.cons_val, Fin.isValue]
    rfl

theorem exists_independent_plane_and_direction (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : GeneratedDegreeBound κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      ∀ s r : κ, trilinear_contraction t v (s • a + r • b) (s • a + r • b) = 0 := by
  let b : Fin 3 → κ := fun i => if i = 0 then 1 else 0
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [b] at this
  have h0 : eval 0 (trilinear_polynomial_matrix t b).det = 0 := by
    rw [RingHom.map_det, trilinear_contraction_basis_expansion]
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    simp [trilinear_contraction]
  obtain ⟨a, ha0, hna, hA⟩ := hz _ h0 b analytic_polynomial_condition_of_special_linear
  rw [RingHom.map_det, trilinear_contraction_basis_expansion] at hA
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have h1 : trilinear_contraction t v a a = 0 := by
    have := congrFun wed_100 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply] at this
    rwa [sum_basis_trilinear] at this
  have h2 : trilinear_contraction t v a b = 0 := by
    have := congrFun wed_100 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.zero_apply] at this
    rwa [sum_basis_trilinear] at this
  have h3 : trilinear_contraction t v b b = 0 := by
    have := congrFun wed_100 2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val, Pi.zero_apply] at this
    rwa [sum_basis_trilinear] at this
  have h_loc_207 : a 0 = 0 := by
    simpa [b, dotProduct, Fin.sum_univ_three] using hna
  refine ⟨v, a, b, height_cons_one_le_sum, ?_, ?_⟩
  · intro h
    apply ha0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp [cross_apply, b] at e1 e2
    funext i
    fin_cases i
    · simpa using h_loc_207
    · simpa using e2
    · simpa using e1
  · intro s r
    unfold trilinear_contraction at h1 h2 h3 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination s ^ 2 * h1 + 2 * s * r * h2 + r ^ 2 * h3

theorem trilinear_swap_left (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    trilinear_contraction t a b c = trilinear_contraction t b a c := by
  unfold trilinear_contraction; ring

theorem trilinear_contraction_swap_right (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    trilinear_contraction t a b c = trilinear_contraction t a c b := by
  unfold trilinear_contraction; ring

theorem symmetric_cubic_add_smul_expansion (t : Fin 3 → Fin 3 → Fin 3 → κ) (x y : Fin 3 → κ) (s r : κ) :
    trilinear_contraction t (s • x + r • y) (s • x + r • y) (s • x + r • y) =
      s ^ 3 * trilinear_contraction t x x x + 3 * s ^ 2 * r * trilinear_contraction t x x y
        + 3 * s * r ^ 2 * trilinear_contraction t y y x + r ^ 3 * trilinear_contraction t y y y := by
  unfold trilinear_contraction; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem trilinear_vanishing_of_singular_pair (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (mat_106 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, trilinear_contraction t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p y : Fin 3 → κ) (hp : ∀ u, trilinear_contraction t p p u = 0) (hy : ∀ u, trilinear_contraction t y y u = 0) :
    crossProduct y p = 0 := by
  by_contra h
  obtain ⟨s, r, eva_108⟩ := mat_106 y p h
  apply eva_108
  rw [symmetric_cubic_add_smul_expansion, hy, hy, hp, hp]
  ring

noncomputable def polynomial_trilinear_contraction (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) : MvPolynomial (Fin 3) κ :=
  C (t 0 0 0) * (a 0 * b 0 * c 0) + C (t 1 1 1) * (a 1 * b 1 * c 1) + C (t 2 2 2) * (a 2 * b 2 * c 2)
  + C (t 0 0 1) * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + C (t 0 0 2) * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + C (t 0 1 1) * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + C (t 0 2 2) * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + C (t 1 1 2) * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + C (t 1 2 2) * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + C (t 0 1 2) * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem eval_trilinear_contraction (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) (y : Fin 3 → κ) :
    eval y (polynomial_trilinear_contraction t a b c) =
      trilinear_contraction t (fun i => eval y (a i)) (fun i => eval y (b i)) (fun i => eval y (c i)) := by
  unfold polynomial_trilinear_contraction trilinear_contraction
  simp only [map_add, map_mul, eval_C]

theorem exists_vector_for_cubic_relation (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : GeneratedDegreeBound κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (c : Fin 3 → κ) (n : Fin 3 → κ) (hn : n ≠ 0) (eventually_cubic_difference_relation : Bool) :
    ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧
      (if eventually_cubic_difference_relation then trilinear_contraction t y y y else trilinear_contraction t c y y) = 0 := by
  have hA := hz (polynomial_trilinear_contraction t (if eventually_cubic_difference_relation then (fun i => X i) else (fun i => C (c i)))
    (fun i => X i) (fun i => X i)) ?_ n hn
  · obtain ⟨y, hy0, hny, hy⟩ := hA
    refine ⟨y, hy0, hny, ?_⟩
    rw [eval_trilinear_contraction] at hy
    cases eventually_cubic_difference_relation <;> simpa using hy
  · rw [eval_trilinear_contraction]
    unfold trilinear_contraction
    cases eventually_cubic_difference_relation <;> simp

noncomputable def transform_triple (e1 e2 p x : Fin 3 → κ) : Fin 3 → κ :=
  x 0 • e1 + x 1 • e2 + x 2 • p

theorem trilinear_contraction_change_basis (t : Fin 3 → Fin 3 → Fin 3 → κ) (e1 e2 p x y z : Fin 3 → κ) :
    trilinear_contraction t (transform_triple e1 e2 p x) (transform_triple e1 e2 p y)
      (transform_triple e1 e2 p z) =
    trilinear_contraction (fun i j k => trilinear_contraction t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k)) x y z := by
  unfold trilinear_contraction transform_triple
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem transform_triple_linear (e1 e2 p x y : Fin 3 → κ) (s r : κ) :
    transform_triple e1 e2 p (s • x + r • y) =
      s • transform_triple e1 e2 p x + r • transform_triple e1 e2 p y := by
  unfold transform_triple
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem transform_triple_surjective (e1 e2 p : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (y : Fin 3 → κ) : ∃ x, y = transform_triple e1 e2 p x := by
  refine ⟨![y ⬝ᵥ crossProduct e2 p / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct p e1 / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct e1 e2 / (crossProduct e1 e2 ⬝ᵥ p)], ?_⟩
  have key : ∀ i, (y ⬝ᵥ crossProduct e2 p) * e1 i + (y ⬝ᵥ crossProduct p e1) * e2 i
      + (y ⬝ᵥ crossProduct e1 e2) * p i = y i * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro i; fin_cases i <;>
    · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue]
      ring
  unfold transform_triple
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hk := key i
  generalize crossProduct e1 e2 ⬝ᵥ p = D at hD hk ⊢
  field_simp
  first
  | linear_combination hk
  | linear_combination (-2) * hk
  | linear_combination 2 * hk
  | linear_combination (-1) * hk

theorem transform_triple_eq_zero_imp (e1 e2 p x : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (hx : transform_triple e1 e2 p x = 0) : x = 0 := by
  have h0 : transform_triple e1 e2 p x ⬝ᵥ crossProduct e2 p = x 0 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold transform_triple; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h1 : transform_triple e1 e2 p x ⬝ᵥ crossProduct p e1 = x 1 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold transform_triple; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h2 : transform_triple e1 e2 p x ⬝ᵥ crossProduct e1 e2 = x 2 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold transform_triple; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hx, zero_dotProduct] at h0 h1 h2
  ext i; fin_cases i
  · exact (mul_eq_zero.mp h0.symm).resolve_right hD
  · exact (mul_eq_zero.mp h1.symm).resolve_right hD
  · exact (mul_eq_zero.mp h2.symm).resolve_right hD

theorem cross_product_eq_zero_of_transform (e1 e2 p x y : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (h : crossProduct (transform_triple e1 e2 p x) (transform_triple e1 e2 p y) = 0) :
    crossProduct x y = 0 := by
  have key : ∀ w : Fin 3 → κ, crossProduct (transform_triple e1 e2 p x)
      (transform_triple e1 e2 p y) ⬝ᵥ transform_triple e1 e2 p w =
      (crossProduct x y ⬝ᵥ w) * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro w
    unfold transform_triple; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [h] at key
  have mul_106 : ∀ w : Fin 3 → κ, crossProduct x y ⬝ᵥ w = 0 := fun w =>
    (mul_eq_zero.mp (by rw [← key w, zero_dotProduct])).resolve_right hD
  ext i
  have := mul_106 (Pi.single i 1)
  simpa [dotProduct_single] using this

theorem trilinear_system_elimination (t : Fin 3 → Fin 3 → Fin 3 → κ) (h_loc_5012 : t 0 0 2 = 0) (h_loc_12801 : t 0 2 2 = 0)
    (h_loc_4888 : t 1 2 2 = 0) (h_loc_21881 : t 2 2 2 = 0) (α β γ lam mu : κ)
    (decode_assignment : α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0)
    (E2 : α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (indexed_polynomial_row : α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (s r : κ) :
    trilinear_contraction t ![α, β, γ] (s • ![1, 0, lam] + r • ![0, 1, mu]) (s • ![1, 0, lam] + r • ![0, 1, mu]) = 0 := by
  unfold trilinear_contraction
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_loc_5012, h_loc_12801, h_loc_4888, h_loc_21881]
  linear_combination s ^ 2 * decode_assignment + 2 * s * r * E2 + r ^ 2 * indexed_polynomial_row

theorem exists_solution_trilinear_system (t : Fin 3 → Fin 3 → Fin 3 → κ) (hd : t 0 0 0 ≠ 0)
    (hBC : t 0 1 2 ≠ 0 ∨ t 1 1 2 ≠ 0) :
    ∃ α β γ lam mu : κ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0 ∧
      α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0 ∧
      α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0 := by
  by_cases hB : t 0 1 2 = 0
  · have hC : t 1 1 2 ≠ 0 := hBC.resolve_left (fun h => h hB)
    refine ⟨-t 0 0 1, t 0 0 0, -((-t 0 0 1) * t 0 1 1 + t 0 0 0 * t 1 1 1) / t 1 1 2,
      -((-t 0 0 1) * t 0 0 1 + t 0 0 0 * t 0 1 1) / (t 0 0 0 * t 1 1 2), 0, Or.inr hd, ?_, ?_, ?_⟩
    · rw [hB]; ring
    · rw [hB]; field_simp; ring
    · rw [hB]; field_simp; ring
  · set B := t 0 1 2 with h_arg_4920
    set C := t 1 1 2 with h_loc_13171
    set α : κ := (1 - C) / (2 * B) with hα
    have h_loc_24293 : 2 * α * B + C = 1 := by rw [hα]; field_simp; ring
    set lam : κ := -(α * t 0 0 0 + t 0 0 1) / (2 * B) with homogeneous_pred
    set r2 : κ := -(α * t 0 0 1 + t 0 1 1 + lam * (α * B + C)) with rea_104
    set add_le_mul_add_div : κ := -(α * t 0 1 1 + t 1 1 1) with hlo_128
    set mu : κ := add_le_mul_add_div - C * r2 / B with h_loc_24055
    refine ⟨α, 1, r2 / B - mu, lam, mu, Or.inr one_ne_zero, ?_, ?_, ?_⟩
    · rw [homogeneous_pred]; field_simp; ring
    · have : (r2 / B - mu) * B + mu * B = r2 := by field_simp; ring
      linear_combination this + rea_104
    · have : (r2 / B - mu) * C + mu * (2 * α * B + 2 * C) = add_le_mul_add_div := by
        rw [show 2 * α * B + 2 * C = 1 + C by linear_combination h_loc_24293, h_loc_24055]; field_simp; ring
      linear_combination this + hlo_128

theorem trilinear_contraction_plane_expansion (t : Fin 3 → Fin 3 → Fin 3 → κ) (h_loc_5012 : t 0 0 2 = 0) (h_loc_12801 : t 0 2 2 = 0)
    (h_loc_4888 : t 1 2 2 = 0) (h_loc_21881 : t 2 2 2 = 0) (hB : t 0 1 2 = 0) (hC : t 1 1 2 = 0)
    (x : Fin 3 → κ) (s r : κ) :
    trilinear_contraction t (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) (s • ![x 0, x 1, 0] + r • ![0, 0, 1])
      (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) = s ^ 3 * trilinear_contraction t x x x := by
  unfold trilinear_contraction
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_loc_5012, h_loc_12801, h_loc_4888, h_loc_21881, hB, hC]
  ring
theorem cubic_plane_section_criterion (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : GeneratedDegreeBound κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (mat_106 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, trilinear_contraction t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p : Fin 3 → κ) (hp0 : p ≠ 0) (hp : ∀ u, trilinear_contraction t p p u = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, trilinear_contraction t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 → crossProduct (s • a + r • b) p ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (funext h)
  have form_nonneg_of_mem : (Pi.single j 1 : Fin 3 → κ) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  have hnp : (Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p ≠ 0 := by
    rw [single_dotProduct]; simpa using hj
  obtain ⟨e1, h_loc_12663, hne1, hQ⟩ := exists_vector_for_cubic_relation t hz p (Pi.single j 1) form_nonneg_of_mem false
  simp only [Bool.false_eq_true, ite_false] at hQ
  have h_loc_4251 : crossProduct e1 p ≠ 0 := by
    intro h
    have key : ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p) • e1 = ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ e1) • p
        + crossProduct (Pi.single j 1) (crossProduct e1 p) := by
      ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [h, hne1, zero_smul, zero_add, map_zero] at key
    exact h_loc_12663 ((smul_eq_zero.mp key).resolve_left hnp)
  obtain ⟨k, hk⟩ : ∃ k, crossProduct e1 p k ≠ 0 := by
    by_contra h
    push Not at h
    exact h_loc_4251 (funext h)
  set e2 : Fin 3 → κ := Pi.single k 1 with intertwine_transformed_operator
  have hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0 := by
    have sum_vanishes_iff_on_uniqueness_sets : ∀ u, crossProduct e1 u ⬝ᵥ p = -(crossProduct e1 p ⬝ᵥ u) := by
      intro u; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    rw [sum_vanishes_iff_on_uniqueness_sets, intertwine_transformed_operator, dotProduct_single, mul_one, neg_ne_zero]
    exact hk
  set t' : Fin 3 → Fin 3 → Fin 3 → κ :=
    fun i j k => trilinear_contraction t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k) with ht'
  have h_loc_22205 : ∀ x y z, trilinear_contraction t (transform_triple e1 e2 p x) (transform_triple e1 e2 p y)
      (transform_triple e1 e2 p z) = trilinear_contraction t' x y z :=
    fun x y z => trilinear_contraction_change_basis t e1 e2 p x y z
  have h_loc_5012 : t' 0 0 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [trilinear_contraction_swap_right, trilinear_swap_left, trilinear_contraction_swap_right]; exact hQ
  have h_loc_12801 : t' 0 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [trilinear_swap_left, trilinear_contraction_swap_right]; exact hp e1
  have h_loc_4888 : t' 1 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [trilinear_swap_left, trilinear_contraction_swap_right]; exact hp e2
  have h_loc_21881 : t' 2 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact hp p
  clear_value t'
  have h_loc_7461 : ∀ x y : Fin 3 → κ, crossProduct x y ≠ 0 →
      ∃ s r : κ, trilinear_contraction t' (s • x + r • y) (s • x + r • y) (s • x + r • y) ≠ 0 := by
    intro x y hxy
    obtain ⟨s, r, hsr⟩ := mat_106 (transform_triple e1 e2 p x) (transform_triple e1 e2 p y)
      (fun h => hxy (cross_product_eq_zero_of_transform e1 e2 p x y hD h))
    refine ⟨s, r, ?_⟩
    rw [← h_loc_22205, transform_triple_linear]
    exact hsr
  have hd : t' 0 0 0 ≠ 0 := by
    intro h0
    have hc : crossProduct (![1, 0, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h; have := congrFun h 1; simp [cross_apply] at this
    obtain ⟨s, r, hsr⟩ := h_loc_7461 _ _ hc
    apply hsr
    unfold trilinear_contraction
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_loc_5012, h_loc_12801, h_loc_4888, h_loc_21881, h0]
    ring
  have hBC : t' 0 1 2 ≠ 0 ∨ t' 1 1 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, hC⟩ := hcon
    obtain ⟨u, hu0, h_loc_6260, h_mem_1520⟩ := exists_vector_for_cubic_relation t hz p (Pi.single j 1) form_nonneg_of_mem true
    simp only [ite_true] at h_mem_1520
    obtain ⟨x, rfl⟩ := transform_triple_surjective e1 e2 p hD u
    rw [h_loc_22205] at h_mem_1520
    have h_ne_zero_926 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hx
      push Not at hx
      apply hu0
      have hu : transform_triple e1 e2 p x = x 2 • p := by
        unfold transform_triple; rw [hx.1, hx.2]; simp
      rw [hu] at h_loc_6260 ⊢
      rw [dotProduct_smul, smul_eq_mul] at h_loc_6260
      rw [(mul_eq_zero.mp h_loc_6260).resolve_right hnp, zero_smul]
    have hc : crossProduct (![x 0, x 1, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [cross_apply] at h0 h1
      rcases h_ne_zero_926 with h' | h'
      · exact h' h1
      · exact h' h0
    obtain ⟨s, r, hsr⟩ := h_loc_7461 _ _ hc
    apply hsr
    rw [trilinear_contraction_plane_expansion t' h_loc_5012 h_loc_12801 h_loc_4888 h_loc_21881 hB hC x s r, h_mem_1520, mul_zero]
  obtain ⟨α, β, γ, lam, mu, hαβ, decode_assignment, E2, indexed_polynomial_row⟩ := exists_solution_trilinear_system t' hd hBC
  have hp3 : p = transform_triple e1 e2 p ![0, 0, 1] := by
    unfold transform_triple; simp
  refine ⟨transform_triple e1 e2 p ![α, β, γ], transform_triple e1 e2 p ![1, 0, lam],
    transform_triple e1 e2 p ![0, 1, mu], ?_, ?_, ?_, ?_⟩
  · intro h
    have := transform_triple_eq_zero_imp e1 e2 p _ hD h
    rcases hαβ with h' | h'
    · exact h' (by simpa using congrFun this 0)
    · exact h' (by simpa using congrFun this 1)
  · intro h
    have := congrFun (cross_product_eq_zero_of_transform e1 e2 p _ _ hD h) 2
    simp [cross_apply] at this
  · intro s r
    rw [← transform_triple_linear, h_loc_22205]
    exact trilinear_system_elimination t' h_loc_5012 h_loc_12801 h_loc_4888 h_loc_21881 α β γ lam mu decode_assignment E2 indexed_polynomial_row s r
  · intro s r eva_108 h
    apply eva_108
    rw [← transform_triple_linear] at h ⊢
    have h' : crossProduct (transform_triple e1 e2 p (s • ![1, 0, lam] + r • ![0, 1, mu]))
        (transform_triple e1 e2 p ![0, 0, 1]) = 0 := by rw [← hp3]; exact h
    have hc := cross_product_eq_zero_of_transform e1 e2 p _ _ hD h'
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [cross_apply] at h0 h1
    simp [h0, h1, transform_triple]

theorem eval_linear_form_2 (n y : Fin 3 → κ) : eval y (polynomial_expression_bound_map_of_monomials n) = n ⬝ᵥ y := by
  simp [polynomial_expression_bound_map_of_monomials, dotProduct, map_sum]

theorem trilinear_contraction_cyclic (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    trilinear_contraction t a b c = trilinear_contraction t c a b := by
  unfold trilinear_contraction; ring

theorem linear_form_is_homogeneous (n : Fin 3 → κ) : (polynomial_expression_bound_map_of_monomials n).IsHomogeneous 1 := by
  unfold polynomial_expression_bound_map_of_monomials
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X κ i).C_mul (n i)

theorem exists_nonvanishing_linear_combination (hL : analytic_continuation_condition_1 κ) (q : GeneratedDegreeBound κ 2) (hq : Prime q) (hh : q.IsHomogeneous 3)
    (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0) : ∃ s r : κ, eval (s • a + r • b) q ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have height_ratio_le : polynomial_expression_bound_map_of_monomials (crossProduct a b) ∣ q := ((hL.2 _ hab).2 q).2 a b rfl hcon
  have mul_map_div_of_fixed : Prime (polynomial_expression_bound_map_of_monomials (crossProduct a b)) := (hL.2 _ hab).1
  have h_loc_24711 := mul_map_div_of_fixed.associated_of_dvd hq height_ratio_le
  obtain ⟨r, hr⟩ := h_loc_24711.symm.dvd
  have hlo_200 : polynomial_expression_bound_map_of_monomials (crossProduct a b) ≠ 0 := mul_map_div_of_fixed.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact hlo_200 hr
  have h1 : (polynomial_expression_bound_map_of_monomials (crossProduct a b)).totalDegree = 1 := (linear_form_is_homogeneous _).totalDegree hlo_200
  have h3 : q.totalDegree = 3 := hh.totalDegree hq.ne_zero
  have := congrArg MvPolynomial.totalDegree hr
  rw [totalDegree_mul_of_isDomain hq.ne_zero hr0, h1, h3] at this
  omega

theorem grid_evaluation_bound : arithmetic_coefficient_condition_3 κ := by
  intro hL q hq hhom
  obtain ⟨t, hF, hP⟩ := eval_polar_eq_half_trilinear_contraction q hhom
  have hz : ∀ A : GeneratedDegreeBound κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0 := by
    intro A hA n hn
    obtain ⟨y, hy0, hy1, hy2⟩ := ((hL.2 n hn).2 A).1 hA
    exact ⟨y, hy0, by rwa [eval_linear_form_2] at hy1, hy2⟩
  have mat_106 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, trilinear_contraction t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0 := by
    intro a b hab
    obtain ⟨s, r, h⟩ := exists_nonvanishing_linear_combination hL q hq hhom a b hab
    refine ⟨s, r, fun h0 => h ?_⟩
    rw [hF, h0, zero_div]
  have key : ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, trilinear_contraction t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 →
        trilinear_contraction t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
        ∃ u, trilinear_contraction t (s • a + r • b) (s • a + r • b) u ≠ 0 := by
    by_cases hs : ∃ p : Fin 3 → κ, p ≠ 0 ∧ ∀ u, trilinear_contraction t p p u = 0
    · obtain ⟨p, hp0, hp⟩ := hs
      obtain ⟨v, a, b, wed_100, hab, hva, h_loc_19713⟩ := cubic_plane_section_criterion t hz mat_106 p hp0 hp
      refine ⟨v, a, b, wed_100, hab, hva, fun s r eva_108 _ => ?_⟩
      by_contra h
      push Not at h
      exact h_loc_19713 s r eva_108 (trilinear_vanishing_of_singular_pair t mat_106 p _ hp h)
    · push Not at hs
      obtain ⟨v, a, b, wed_100, hab, hva⟩ := exists_independent_plane_and_direction t hz
      exact ⟨v, a, b, wed_100, hab, hva, fun s r eva_108 _ => hs _ eva_108⟩
  obtain ⟨v, a, b, wed_100, hab, hva, eval2_smul_of_is_homogeneous⟩ := key
  obtain ⟨w, hw⟩ := trilinear_restriction_nonvanishing t a b hab (mat_106 a b hab) eval2_smul_of_is_homogeneous
  refine ⟨v, w, crossProduct a b, wed_100, hab, ?_, ?_⟩
  · refine ((hL.2 _ hab).2 (cont_diff_and_polynomial_of_linear_generators v q)).2 a b rfl (fun α β => ?_)
    rw [hP, trilinear_contraction_cyclic, hva, zero_div]
  · intro y hy1 hy2 h_loc_18248
    rw [eval_linear_form_2] at hy1
    obtain ⟨s, r, rfl⟩ := exists_linear_combination_of_cross_dot_zero a b y hab hy1
    apply hw s r
    · rw [hF] at h_loc_18248
      linear_combination 6 * h_loc_18248
    · rw [hP] at hy2
      linear_combination 2 * hy2
open Matrix in
theorem mul_vec_cross_product_vec_mul {R : Type} [CommRing R] (J : Matrix (Fin 3) (Fin 3) R) (x y : Fin 3 → R) :
    J *ᵥ (crossProduct (x ᵥ* J) (y ᵥ* J)) = J.det • crossProduct x y := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.det_fin_three, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

theorem cross_product_is_homogeneous {x y : Fin 3 → GeneratedDegreeBound κ 2} {e e' : ℕ} (hx : ∀ i, (x i).IsHomogeneous e)
    (hy : ∀ i, (y i).IsHomogeneous e') (i : Fin 3) : (crossProduct x y i).IsHomogeneous (e + e') := by
  fin_cases i <;> simp [cross_apply] <;> exact ((hx _).mul (hy _)).sub ((hx _).mul (hy _))

theorem dvd_of_mem_span_of_degree_lt {A B u : GeneratedDegreeBound κ 2} {e : ℕ} (hA : CommonFormallyEtaleHypersurfaceChart A) (hB : CommonFormallyEtaleHypersurfaceChart B) (hu : u.IsHomogeneous e)
    (he : e < B.totalDegree) (h : u ∈ Ideal.span {A, B}) : A ∣ u := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  have h1 : homogeneousComponent e u = u := by
    rw [homogeneousComponent_of_mem (m := e) hu]
    simp
  rw [← h1, ← hab, map_add]
  refine dvd_add (hA.dvd_homogeneous_component (dvd_mul_left _ _) e) ?_
  have h2 : homogeneousComponent e (b * B) = 0 := by
    by_contra h0
    obtain ⟨t, ht⟩ := hB.dvd_homogeneous_component (dvd_mul_left B b) e
    have exc_101 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact h0 ht
    have h3 := totalDegree_mul_of_isDomain hB.1 exc_101
    rw [← ht, (homogeneousComponent_isHomogeneous e _).totalDegree h0] at h3
    omega
  rw [h2]
  exact dvd_zero _

theorem exists_section_derivative_eq_scalar_mul_pow (f : E291425.DifferentialLieComparison κ 2) (q : GeneratedDegreeBound κ 2) (hq : q.IsHomogeneous 3) (tan_101 : q ≠ 0)
    (h : q ^ (f.d - 1) ∣ f.exists_section_derivative_matrix) : ∃ c : κ, c ≠ 0 ∧ f.exists_section_derivative_matrix = C c * q ^ (f.d - 1) := by
  obtain ⟨g, hg⟩ := h
  have hj := f.section_derivative_matrix_ne_zero
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hj hg
  have h1 := totalDegree_mul_of_isDomain (pow_ne_zero (f.d - 1) tan_101) hg0
  rw [← hg, f.section_derivative_matrix_homogeneous.totalDegree hj, (hq.pow (f.d - 1)).totalDegree (pow_ne_zero _ tan_101)] at h1
  have h2 : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h2
  refine ⟨g.coeff 0, fun h0 => hg0 (by rw [h2, h0, C_0]), by rw [hg, mul_comm, ← h2]⟩


theorem valuation_of_prime_and_dedekind_conditions : arithmetic_evaluation_condition_6 κ := by
  intro h_arg_2144 h_arg_379 h_arg_11877 h_loc_23185 field_valuation_valid f q hd hq hq3 hfix
  obtain ⟨v, w, n, wed_100, hn, height_ratio_le, h_ne_zero_195⟩ := field_valuation_valid q hq hq3
  obtain ⟨hl, h_le_4045⟩ := h_arg_379.2 n hn
  have tan_101 : q ≠ 0 := hq.ne_zero
  have hE : ¬ polynomial_expression_bound_map_of_monomials n ∣ cont_diff_and_polynomial_of_linear_generators w q := by
    intro h
    have h0 : eval 0 q = 0 := by
      rw [eval_zero, constantCoeff_eq]
      exact hq3.coeff_eq_zero (by simp)
    obtain ⟨y, hy0, hy1, hy2⟩ := (h_le_4045 q).1 h0
    obtain ⟨r, hr⟩ := h
    exact hy0 (h_ne_zero_195 y hy1 (by rw [hr, eval_mul, hy1, zero_mul]) hy2)
  obtain ⟨c, hc⟩ := hfix
  obtain ⟨c', h_ne_zero_1184, hc'⟩ := exists_section_derivative_eq_scalar_mul_pow f q hq3 tan_101 ((h_loc_23185 2 f hd).1 q hq ⟨c, hc⟩)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hc
    exact tan_101 (f.pull_injective (by rw [hc, map_zero]))
  have coefficient_linear_map_3 : ∀ m : Fin 3 → κ, (polynomial_expression_bound_map_of_monomials m : GeneratedDegreeBound κ 2).IsHomogeneous 1 := fun m =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have mem_adjoint_orbit_approximation_1 : ∀ u : Fin 3 → κ, (cont_diff_and_polynomial_of_linear_generators u q).IsHomogeneous 2 := fun u =>
    IsHomogeneous.sum _ _ _ fun i _ => (hq3.pderiv (i := i)).C_mul _
  have hw0 : cont_diff_and_polynomial_of_linear_generators w q ≠ 0 := fun h => hE (h ▸ dvd_zero _)
  have h_lt_457 : ∀ x : κ, f.pull (C x) = C x := fun x => (f.pull).commutes x
  have exi_115 : ∀ (y : Fin 3 → κ) (A : GeneratedDegreeBound κ 2), eval y (f.pull A) = eval (f.cont_diff_at_complex_linear_apply y) A := fun y A => by
    simpa using f.aeval_pull y A
  obtain ⟨J, blo_104⟩ : ∃ J : Matrix (Fin 3) (Fin 3) (GeneratedDegreeBound κ 2), J = Matrix.of fun i j => pderiv j (f.F i) := ⟨_, rfl⟩
  have h_loc_2086 : f.exists_section_derivative_matrix = J.det := by rw [blo_104]; rfl
  have h_loc_620 : ∀ i j, J i j = pderiv j (f.F i) := fun i j => by rw [blo_104]; rfl
  obtain ⟨G, hG⟩ : ∃ G : Fin 3 → GeneratedDegreeBound κ 2, G = fun i => f.pull (pderiv i q) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → GeneratedDegreeBound κ 2, Q = fun i => pderiv i q := ⟨_, rfl⟩
  obtain ⟨polynomial_scale_index, h_lt_825⟩ : ∃ polynomial_scale_index : Fin 3 → GeneratedDegreeBound κ 2, polynomial_scale_index = fun i => C (crossProduct v w i) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → GeneratedDegreeBound κ 2, a = crossProduct (Matrix.vecMul polynomial_scale_index J) Q := ⟨_, rfl⟩
  have h_loc_21509 : Matrix.vecMul G J = (C (c * f.d) * q ^ (f.d - 1)) • Q := by
    ext j
    have h1 := f.pderiv_pull q j
    rw [hc] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, hG, hQ, h_loc_620]
    rw [← h1, pderiv_C_mul, Derivation.leibniz_pow, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
    ring_nf
  have hlo_102 : (C (c * f.d) * q ^ (f.d - 1)) • Matrix.mulVec J a = J.det • crossProduct polynomial_scale_index G := by
    have h1 := mul_vec_cross_product_vec_mul J polynomial_scale_index G
    rw [h_loc_21509, map_smul, Matrix.mulVec_smul] at h1
    rw [ha]
    exact h1
  have hpp : ∀ u : Fin 3 → κ, f.pull (cont_diff_and_polynomial_of_linear_generators u q) = ∑ i, C (u i) * G i := fun u => by
    simp [cont_diff_and_polynomial_of_linear_generators, map_sum, map_mul, h_lt_457, hG]
  have hcomp : ∀ k, crossProduct polynomial_scale_index G k = C (w k) * f.pull (cont_diff_and_polynomial_of_linear_generators v q) - C (v k) * f.pull (cont_diff_and_polynomial_of_linear_generators w q) := by
    intro k
    rw [hpp, hpp]
    fin_cases k <;> simp [cross_apply, h_lt_825, Fin.sum_univ_three] <;> ring
  have h_ne_zero_861 : f.pull (polynomial_expression_bound_map_of_monomials n) ≠ 0 := (map_ne_zero_iff _ f.pull_injective).2 hl.ne_zero
  have hA := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (f.is_homogeneous_pull (coefficient_linear_map_3 n)) h_ne_zero_861
  have hB := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (f.is_homogeneous_pull (mem_adjoint_orbit_approximation_1 w)) ((map_ne_zero_iff _ f.pull_injective).2 hw0)
  have hQf := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous hq3 tan_101
  have h_loc_7614 : polynomial_triple_condition (f.pull (polynomial_expression_bound_map_of_monomials n)) (f.pull (cont_diff_and_polynomial_of_linear_generators w q)) q := by
    intro y h1 h2 h3
    apply f.common_zero_eq_zero y
    have h4 : f.cont_diff_at_complex_linear_apply y = 0 := h_ne_zero_195 _ (by rw [← exi_115]; exact h1) (by rw [← exi_115]; exact h2)
      (by rw [← exi_115, hc, eval_mul, eval_pow, h3, zero_pow (by have := f.d_pos; omega), mul_zero])
    intro i
    have h5 := congrFun h4 i
    simpa [DifferentialLieComparison.cont_diff_at_complex_linear_apply] using h5
  have h_mem_2268 : ∀ X, f.pull (polynomial_expression_bound_map_of_monomials n) ∣ X → X ∈ Ideal.span {f.pull (polynomial_expression_bound_map_of_monomials n), f.pull (cont_diff_and_polynomial_of_linear_generators w q)} :=
    fun X ⟨r, hr⟩ => Ideal.mem_span_pair.2 ⟨r, 0, by rw [hr]; ring⟩
  have h_mem_1051 : f.pull (polynomial_expression_bound_map_of_monomials n) ∣ f.pull (cont_diff_and_polynomial_of_linear_generators v q) := map_dvd f.pull height_ratio_le
  have hXI : ∀ k, crossProduct polynomial_scale_index G k ∈ Ideal.span {f.pull (polynomial_expression_bound_map_of_monomials n), f.pull (cont_diff_and_polynomial_of_linear_generators w q)} := fun k => by
    rw [hcomp k]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (h_mem_2268 _ h_mem_1051))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have dif_105 : J.det ≠ 0 := h_loc_2086 ▸ f.section_derivative_matrix_ne_zero
  have hsa : ∀ i, (C (c * f.d) * q ^ (f.d - 1)) * a i ∈ Ideal.span {f.pull (polynomial_expression_bound_map_of_monomials n), f.pull (cont_diff_and_polynomial_of_linear_generators w q)} := by
    intro i
    have h1 := congrArg (fun x => Matrix.mulVec (Matrix.adjugate J) x) hlo_102
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (C (c * f.d) * q ^ (f.d - 1)) * a i = Matrix.mulVec (Matrix.adjugate J) (crossProduct polynomial_scale_index G) i :=
      mul_left_cancel₀ dif_105 (by rw [← h2]; ring)
    rw [h3]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hXI k)
  have h_loc_10918 : ∀ j, (Matrix.vecMul polynomial_scale_index J j).IsHomogeneous (f.d - 1) := fun j => by
    simp only [Matrix.vecMul, dotProduct, h_lt_825, h_loc_620]
    exact IsHomogeneous.sum _ _ _ fun i _ => ((f.hom i).pderiv).C_mul _
  have h_loc_6632 : ∀ j, (Q j).IsHomogeneous 2 := fun j => by
    rw [hQ]
    exact hq3.pderiv
  have h_loc_16679 : ∀ i, (C (c * f.d) * a i).IsHomogeneous ((f.d - 1) + 2) := fun i => by
    rw [ha]
    exact (cross_product_is_homogeneous h_loc_10918 h_loc_6632 i).C_mul _
  have hAa : ∀ i, f.pull (polynomial_expression_bound_map_of_monomials n) ∣ C (c * f.d) * a i := fun i =>
    dvd_of_mem_span_of_degree_lt hA.1 hB.1 (h_loc_16679 i) (by rw [hB.2]; omega)
      (h_arg_11877 _ _ q _ (f.d - 1) hA.1 hB.1 hQf.1 (by rw [hA.2]; have := f.d_pos; omega)
        (by rw [hB.2]; have := f.d_pos; omega) (by rw [hQf.2]; omega) h_loc_7614
        (by rw [show q ^ (f.d - 1) * (C (c * f.d) * a i) = (C (c * f.d) * q ^ (f.d - 1)) * a i by ring]
            exact hsa i))
  have h_loc_504 : ¬ IsUnit (f.pull (polynomial_expression_bound_map_of_monomials n)) := fun hu => by
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have h := hA.2
    rw [hr, totalDegree_C] at h
    omega
  obtain ⟨p, hpi, h_mem_2162⟩ := WfDvdMonoid.exists_irreducible_factor h_loc_504 h_ne_zero_861
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  have h_loc_2793 : ∀ k, C (c * f.d) * Matrix.mulVec J a k = C c' * crossProduct polynomial_scale_index G k := by
    intro k
    have h1 := congrFun hlo_102 k
    simp only [Pi.smul_apply, smul_eq_mul, ← h_loc_2086, hc'] at h1
    apply mul_left_cancel₀ (pow_ne_zero (f.d - 1) tan_101)
    linear_combination h1
  have h_loc_17546 : ∀ k, p ∣ C (c * f.d) * Matrix.mulVec J a k := fun k => by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (h_mem_2162.trans (hAa i)) _
  obtain ⟨k, hk⟩ := Function.ne_iff.1 wed_100
  have h_monic_25 : p ∣ f.pull (cont_diff_and_polynomial_of_linear_generators w q) := by
    have h1 := h_loc_17546 k
    rw [h_loc_2793 k, hcomp k] at h1
    have h2 := (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 h_ne_zero_1184).map C)).1 h1
    have h3 : p ∣ C (v k) * f.pull (cont_diff_and_polynomial_of_linear_generators w q) := by
      have h4 := dvd_sub (dvd_mul_of_dvd_right (h_mem_2162.trans h_mem_1051) (C (w k))) h2
      rwa [sub_sub_cancel] at h4
    exact (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 hk).map C)).1 h3
  obtain ⟨q', hq', hiff⟩ := h_arg_2144 2 f p hp
  have h1 : q' ∣ polynomial_expression_bound_map_of_monomials n := (hiff _).1 h_mem_2162
  have h2 : q' ∣ cont_diff_and_polynomial_of_linear_generators w q := (hiff _).1 h_monic_25
  exact hE ((hq'.associated_of_dvd hl h1).symm.dvd.trans h2)
theorem cubic_coeff_nonneg : not_bounded_parameter_set_of_prime_cubic κ := valuation_of_prime_and_dedekind_conditions eventually_distance_bound_of_rationality exists_branched_fibers_and_pullback (not_algebraic_independent_of_integer_relation exists_branched_fibers_and_pullback) (exists_automorphy_operator eventually_distance_bound_of_rationality) (grid_evaluation_bound exists_branched_fibers_and_pullback)

end AlgebraicCoordinates_1.multivariate_polynomial_analytic_hypothesis
