module
public import P.HomogeneousRelationOrGradientHeightBou_M28860
import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial w_arith.V.EffectiveForm_1 AbcStatement_1

section Norm

variable {σ : Type}

private def iterated_polynomial_size (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_eq_sum_of_support_subset_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : iterated_polynomial_size P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nested_polynomial_size_add_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 (support_add (p := P) (q := Q)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem polynomial_size_sum_le_1 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem polynomial_size_monomial_le (m : σ →₀ ℕ) (c : ℤ) : iterated_polynomial_size (monomial m c) = c.natAbs := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 support_monomial_subset, Finset.sum_singleton]
  simp

private theorem coeff_le_degree_of_nonneg (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  rw [Finsupp.sum]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private theorem sum_sub_single_add_one {m : σ →₀ ℕ} {i : σ} (hi : m i ≠ 0) :
    ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
  have h : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  conv_rhs => rw [← h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem pderiv_degree_and_size_bounds (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧
      iterated_polynomial_size (pderiv i P) ≤ iterated_polynomial_size P * P.totalDegree := by
  classical
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases hi : m i = 0
    · simp [hi]
    · have h1 := sum_sub_single_add_one hi
      have h2 := le_totalDegree hm
      by_cases hc : P.coeff m * (m i : ℤ) = 0
      · simp [hc]
      · rw [totalDegree_monomial _ hc]
        omega
  · refine (polynomial_size_sum_le_1 _ _).trans ?_
    calc ∑ m ∈ P.support, iterated_polynomial_size (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [polynomial_size_monomial_le, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((coeff_le_degree_of_nonneg m i).trans (le_totalDegree hm))
      _ = iterated_polynomial_size P * P.totalDegree := by rw [iterated_polynomial_size, Finset.sum_mul]

private theorem iterated_pderiv_degree_and_height_le (i : σ) (P : MvPolynomial σ ℤ) (j : ℕ) :
    ((pderiv i)^[j] P).totalDegree ≤ P.totalDegree - j ∧
      iterated_polynomial_size ((pderiv i)^[j] P) ≤ iterated_polynomial_size P * P.totalDegree ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := pderiv_degree_and_size_bounds i ((pderiv i)^[j] P)
    refine ⟨by omega, h2.trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih.2 (ih.1.trans (Nat.sub_le _ _))

end Norm

section Root

variable {τ K : Type} [Field K]

private def specialize_except_none_1 (y : τ → K) : MvPolynomial (Option τ) ℤ →ₐ[ℤ] Polynomial K :=
  aeval fun o : Option τ => o.elim Polynomial.X fun i => Polynomial.C (y i)

private theorem derivative_specialize_except_none (y : τ → K) (P : MvPolynomial (Option τ) ℤ) :
    Polynomial.derivative (specialize_except_none_1 y P) = specialize_except_none_1 y (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize_except_none_1]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [specialize_except_none_1, Derivation.leibniz, hp] at * <;> ring

private theorem eval_specialize_except_none (y : τ → K) (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (specialize_except_none_1 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize_except_none_1]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp => cases o <;> simp [specialize_except_none_1, hp] at *

private theorem specialize_injective_of_independent [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (specialize_except_none_1 y) := by
  have h : specialize_except_none_1 y = (Polynomial.mapAlgHom (aeval y)).comp (optionEquivLeft ℤ τ).toAlgHom := by
    refine MvPolynomial.algHom_ext fun o => ?_
    cases o <;> simp [specialize_except_none_1, optionEquivLeft_X_none, optionEquivLeft_X_some]
  rw [h, AlgHom.coe_comp, Polynomial.coe_mapAlgHom]
  refine (Polynomial.map_injective _ fun p q hpq => ?_).comp (optionEquivLeft ℤ τ).injective
  refine map_injective _ (algebraMap ℤ ℚ).injective_int (hy ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

private theorem iterate_derivative_specialize_1 (y : τ → K) (P : MvPolynomial (Option τ) ℤ)
    (j : ℕ) : Polynomial.derivative^[j] (specialize_except_none_1 y P) = specialize_except_none_1 y ((pderiv none)^[j] P) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      derivative_specialize_except_none]

private theorem exists_polynomial_with_double_root [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (hx : Alg_102 g y x) :
    ∃ R : MvPolynomial (Option τ) ℤ, Bounded_1 ((g + 1) ^ 2) R ∧
      aeval (fun o : Option τ => o.elim x y) R = 0 ∧
      aeval (fun o : Option τ => o.elim x y) (pderiv none R) ≠ 0 := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
  set q := specialize_except_none_1 y H
  have hq : q ≠ 0 := fun h => h_ne_zero_173 (specialize_injective_of_independent hy (h.trans (map_zero _).symm))
  have h_loc_11490 : ∀ j, (Polynomial.derivative^[j] q).eval x =
      aeval (fun o : Option τ => o.elim x y) ((pderiv none)^[j] H) := fun j => by
    rw [iterate_derivative_specialize_1, eval_specialize_except_none]
  set m := q.rootMultiplicity x
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).mpr (by
    rw [Polynomial.IsRoot, eval_specialize_except_none]; exact h_loc_17913)
  have h_loc_14836 : aeval (fun o : Option τ => o.elim x y) ((pderiv none)^[m] H) ≠ 0 := by
    rw [← h_loc_11490, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq)
  have hsucc : (pderiv none)^[m] H = pderiv none ((pderiv none)^[m - 1] H) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Function.iterate_succ_apply']
  obtain ⟨exists_weighted_homogeneous_monic_relation, hnorm⟩ := iterated_pderiv_degree_and_height_le none H (m - 1)
  have exists_homogeneous_specialization : m ≤ g := by
    by_contra hlt
    have h0 : ((pderiv none)^[m - 1] H).totalDegree = 0 := by have := h_loc_24104.1; omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [hsucc, h0, pderiv_C, map_zero] at h_loc_14836
    exact h_loc_14836 rfl
  have hsize : g + g * g ≤ (g + 1) ^ 2 := by nlinarith
  have hg2 : g ≤ (g + 1) ^ 2 := by nlinarith
  refine ⟨(pderiv none)^[m - 1] H, ⟨exists_weighted_homogeneous_monic_relation.trans ((Nat.sub_le _ _).trans (h_loc_24104.1.trans hg2)), ?_⟩, ?_,
    by rwa [← hsucc]⟩
  · change iterated_polynomial_size _ ≤ _
    calc iterated_polynomial_size ((pderiv none)^[m - 1] H) ≤ 2 ^ g * g ^ g := by
          refine hnorm.trans (Nat.mul_le_mul h_loc_24104.2 ?_)
          exact (Nat.pow_le_pow_left h_loc_24104.1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ g * (2 ^ g) ^ g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (g + g * g) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((g + 1) ^ 2) := Nat.pow_le_pow_right (by omega) hsize
  · rw [← h_loc_11490]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)

end Root

section Laws

variable {σ : Type}

private theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_of_variable_or_constant (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, hC, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0
  simpa using hC 1 (by simp [Nat.one_le_two_pow])

private theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

private theorem bounded_neg {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (-P) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g P P
  exact hneg hP

private theorem bounded_add_2 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P + Q) := by
  obtain ⟨-, -, -, -, -, log_height_add_le_of_finrank_le, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g P Q
  exact log_height_add_le_of_finrank_le hP hQ

private theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q
  exact hmul hP hQ

private theorem bounded_pderiv_3 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g P P
  exact hpd hP i

private theorem bounded_rename_of_le {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (f : σ → τ) : Bounded_1 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ := bombieri_lang_height_conjecture_holds_1 σ τ g g P P
  exact h_loc_25116 hP f

private theorem bounded_sum_and_prod {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded_1 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, commuting_matrix_polynomial_relation, -⟩ := bombieri_lang_height_conjecture_holds_1 σ ι g g 0 0
  exact commuting_matrix_polynomial_relation s f hf

private theorem bounded_det_2 {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded_1 g (M i j)) :
    Bounded_1 (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, dif_105, -⟩ := bombieri_lang_height_conjecture_holds_1 σ ι g g 0 0
  exact dif_105 M hM

end Laws

section Chain

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

omit [DecidableEq ι] in
private theorem derivation_mv_polynomial_aeval (D : Derivation ℚ K K) (v : ι → K) (P : MvPolynomial ι ℤ) :
    D (aeval v P) = ∑ j, aeval v (pderiv j P) * D (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have h_loc_6107 : ∑ j, aeval v p * aeval v ((Pi.single j 1 : ι → MvPolynomial ι ℤ) n) * D (v j) =
        aeval v p * D (v n) := by
      rw [Finset.sum_eq_single n (fun j _ hj => by simp [Ne.symm hj])
        (fun h => absurd (Finset.mem_univ n) h)]
      simp
    rw [h_loc_6107, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

private def clear_denominators_substitution (den num : ι → MvPolynomial ι ℤ) (A : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ b, pderiv b A * num b * ∏ b' ∈ Finset.univ.erase b, den b'

private theorem prod_den_mul_derivation_aeval (x : ι → K) (D : Derivation ℚ K K) (den num : ι → MvPolynomial ι ℤ)
    (hden : ∀ b, aeval x (den b) * D (x b) = aeval x (num b)) (A : MvPolynomial ι ℤ) :
    aeval x (∏ b, den b) * D (aeval x A) = aeval x (clear_denominators_substitution den num A) := by
  rw [derivation_mv_polynomial_aeval, Finset.mul_sum, clear_denominators_substitution, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hΔ : aeval x (∏ b, den b) =
      aeval x (den b) * ∏ b' ∈ Finset.univ.erase b, aeval x (den b') := by
    rw [map_prod]
    exact (Finset.mul_prod_erase _ (fun b => aeval x (den b)) (Finset.mem_univ b)).symm
  rw [hΔ, map_mul, map_mul, map_prod, ← hden b]
  ring

private theorem clear_evaluation_denominators (x : ι → K) (D : Derivation ℚ K K) (den num : ι → MvPolynomial ι ℤ)
    (hden : ∀ b, aeval x (den b) * D (x b) = aeval x (num b)) {A B : MvPolynomial ι ℤ} {u : K}
    (hu : aeval x B * u = aeval x A) :
    aeval x (B * B * ∏ b, den b) * D u =
      aeval x (B * clear_denominators_substitution den num A - A * clear_denominators_substitution den num B) := by
  have h1 := prod_den_mul_derivation_aeval x D den num hden A
  have h2 := prod_den_mul_derivation_aeval x D den num hden B
  have hl : D (aeval x A) = aeval x B * D u + u * D (aeval x B) := by
    rw [← hu, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [map_sub, map_mul, map_mul, map_mul, map_mul]
  linear_combination aeval x B * h1 - aeval x A * h2 -
    aeval x B * aeval x (∏ b, den b) * hl - aeval x (∏ b, den b) * D (aeval x B) * hu

private theorem bounded_cleared_derivative {den num : ι → MvPolynomial ι ℤ} {A : MvPolynomial ι ℤ}
    {h s c : ℕ} (hc : Fintype.card ι ≤ c) (hden : ∀ b, Bounded_1 s (den b))
    (hnum : ∀ b, Bounded_1 s (num b)) (hA : Bounded_1 h A) :
    Bounded_1 (2 * h + s + c * s + c) (clear_denominators_substitution den num A) := by
  have h_loc_5629 : ∀ b ∈ (Finset.univ : Finset ι),
      Bounded_1 (2 * h + s + c * s) (pderiv b A * num b * ∏ b' ∈ Finset.univ.erase b, den b') := by
    intro b _
    have hp := (bounded_sum_and_prod (Finset.univ.erase b) den fun b' _ => hden b').2
    have hcard : (Finset.univ.erase b).card ≤ c := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]; omega
    refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_pderiv_3 hA b) (hnum b)) hp)
    have := Nat.mul_le_mul_right s hcard
    omega
  have hsum := (bounded_sum_and_prod _ _ h_loc_5629).1
  refine effective_form_bound_mono ?_ hsum
  rw [Finset.card_univ]
  omega

end Chain

private theorem pow_le_generator_step {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G') (g : ℕ) :
    (g + 2) ^ 100 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, exists_strip_exp_power⟩ := hS
  have exists_square_parameter_configuration : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold power_growth_bound
      calc b ≤ a + b + 2 := by omega
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _) (hG b)
  have homogeneous_component_eq_self_1 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact exists_square_parameter_configuration _)
  have h1 : G g ≤ G' g := by
    refine le_trans ?_ (exists_strip_exp_power g)
    rw [Function.iterate_succ_apply]
    exact homogeneous_component_eq_self_1 8 (G g)
  have h2 : (g + 2) ^ 100 ≤ power_growth_bound a g := by
    unfold power_growth_bound
    calc (g + 2) ^ 100 ≤ (g + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            ((show 100 = 10 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_left (by omega) 2))
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact h2.trans ((hG g).trans h1)

private theorem degree_cost_le_iterate (g c : ℕ) (hc : c ≤ g + 1) :
    let W := 4 * g + 2 + 2 * (g + 1) ^ 2 + c * (2 * (g + 1) ^ 2) + c
    W + c * (W + c) ≤ (g + 2) ^ 100 := by
  intro W
  have hs : c * (2 * (g + 1) ^ 2) ≤ 2 * (g + 2) ^ 3 := by
    calc c * (2 * (g + 1) ^ 2) ≤ (g + 2) * (2 * (g + 2) ^ 2) := by
          apply Nat.mul_le_mul (by omega)
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2 * (g + 2) ^ 3 := by ring
  have det_eq_weight_two_minor : 2 * (g + 1) ^ 2 ≤ 2 * (g + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hN : 2 ≤ g + 2 := by omega
  have hN2 : (g + 2) * 2 ≤ (g + 2) ^ 2 := by nlinarith
  have size_le_theta_pow : (g + 2) ^ 2 * 2 ≤ (g + 2) ^ 3 := by nlinarith
  have hW : W ≤ 7 * (g + 2) ^ 3 := by
    simp only [W]; nlinarith
  have h_loc_17032 : c * (W + c) ≤ (g + 2) * (8 * (g + 2) ^ 3) := by
    apply Nat.mul_le_mul (by omega); nlinarith
  have h4 : (g + 2) ^ 4 * 16 ≤ (g + 2) ^ 8 := by
    have : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left hN _
    calc (g + 2) ^ 4 * 16 ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_left _ this
      _ = (g + 2) ^ 8 := by ring
  have h_loc_9582 : (g + 2) ^ 8 ≤ (g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
  have hA : W + c * (W + c) ≤ (g + 2) ^ 4 * 16 := by
    have e1 : (g + 2) * (8 * (g + 2) ^ 3) = 8 * (g + 2) ^ 4 := by ring
    have e2 : 7 * (g + 2) ^ 3 ≤ 7 * (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  omega

theorem integral_matrix_polynomial_witness : IntegralMatrixWitness quotient_size_bounds_deriv_and_jacobian := by
  intro a G G' hS g P T hP
  have h_loc_15676 := pow_le_generator_step hS g
  obtain ⟨hMr, hind, halg, -⟩ := hP
  have hR : ∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, Bounded_1 ((g + 1) ^ 2) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0 :=
    fun b => exists_polynomial_with_double_root hind (halg b)
  refine ⟨hR, fun hD => ?_⟩
  choose R hRb hlo_118 hR1 using hR
  have com_102 : ∀ b (Q : MvPolynomial (Option (Fin P.n)) ℤ),
      aeval P.x (rename (fun o : Option (Fin P.n) => o.elim b T) Q) =
        aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) Q := by
    intro b Q
    have hcomp : P.x ∘ (fun o : Option (Fin P.n) => o.elim b T) =
        fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
      funext o
      cases o <;> rfl
    rw [aeval_rename, hcomp]
  set den : Fin (P.M + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun b => rename (fun o : Option (Fin P.n) => o.elim b T) (pderiv none (R b)) with h_arg_9923
  set num : Fin P.n → Fin (P.M + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun j b => -rename (fun o : Option (Fin P.n) => o.elim b T) (pderiv (some j) (R b))
    with h_arg_8810
  have h_loc_14399 : ∀ b, aeval P.x (den b) ≠ 0 := fun b => by
    simp only [h_arg_9923]
    rw [com_102]
    exact hR1 b
  have h_ne_zero_829 : aeval P.x (∏ b, den b) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => h_loc_14399 b
  have hdx : ∀ j b, aeval P.x (den b) * P.aev_100 j (P.x b) = aeval P.x (num j b) := by
    intro j b
    simp only [h_arg_9923, h_arg_8810, map_neg, com_102]
    have h := derivation_mv_polynomial_aeval (P.aev_100 j)
      (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (R b)
    have hD' : ∀ i, P.aev_100 j (P.x (T i)) = if i = j then 1 else 0 := fun i => hD i j
    rw [hlo_118 b, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, hD', mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    linear_combination -h
  have hs : ∀ j b, Bounded_1 (2 * (g + 1) ^ 2) (den b) ∧ Bounded_1 (2 * (g + 1) ^ 2) (num j b) :=
    fun j b => ⟨bounded_rename_of_le (bounded_pderiv_3 (hRb b) _) _,
      bounded_neg (bounded_rename_of_le (bounded_pderiv_3 (hRb b) _) _)⟩
  have hn : P.n ≤ P.M + 1 := by
    have hinj : Function.Injective T := fun i i' h => hind.injective (by simp [h])
    simpa using Fintype.card_le_of_injective T hinj
  have log_height_le_of_size_bound := degree_cost_le_iterate g (P.M + 1) (by omega)
  simp only at log_height_le_of_size_bound
  have hderiv : ∀ (u : P.K) (j : Fin P.n) (A B : MvPolynomial (Fin (P.M + 1)) ℤ),
      Bounded_1 g A → Bounded_1 g B → aeval P.x B * u = aeval P.x A →
      Bounded_1 (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1))
        (B * clear_denominators_substitution den (num j) A - A * clear_denominators_substitution den (num j) B) ∧
      Bounded_1 (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1))
        (B * B * ∏ b, den b) ∧
      aeval P.x (B * B * ∏ b, den b) * P.aev_100 j u =
        aeval P.x (B * clear_denominators_substitution den (num j) A - A * clear_denominators_substitution den (num j) B) := by
    intro u j A B hA hB hu
    have h_loc_24499 := bounded_cleared_derivative (den := den) (num := num j) (c := P.M + 1) (by simp)
      (fun b => (hs j b).1) (fun b => (hs j b).2) hA
    have h_loc_13642 := bounded_cleared_derivative (den := den) (num := num j) (c := P.M + 1) (by simp)
      (fun b => (hs j b).1) (fun b => (hs j b).2) hB
    have hΔ := (bounded_sum_and_prod Finset.univ den fun b _ => (hs j b).1).2
    rw [Finset.card_univ, Fintype.card_fin] at hΔ
    have hsub := bounded_add_2 (mv_polynomial_mul_bounded_add hB h_loc_24499) (bounded_neg (mv_polynomial_mul_bounded_add hA h_loc_13642))
    rw [← sub_eq_add_neg] at hsub
    refine ⟨effective_form_bound_mono ?_ hsub, effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add hB hB) hΔ),
      clear_evaluation_denominators P.x (P.aev_100 j) den (num j) (hdx j) hu⟩
    · omega
    · omega
  refine ⟨fun u j hu => ?_, fun u hu => ?_⟩
  · obtain ⟨A, B, hA, hB, hB0, h_ne_zero_1238⟩ := hu
    obtain ⟨hN, h_exists_127, heq⟩ := hderiv u j A B hA hB h_ne_zero_1238
    refine ⟨_, _, effective_form_bound_mono ?_ hN, effective_form_bound_mono ?_ h_exists_127, ?_, heq⟩
    · omega
    · omega
    · simp only [map_mul]
      exact mul_ne_zero (mul_ne_zero hB0 hB0) h_ne_zero_829
  · choose A B hA hB hB0 h_ne_zero_1238 using hu
    by_cases hz : ∃ i, aeval P.x (A i) = 0
    · obtain ⟨i, hi⟩ := hz
      have hu0 : u i = 0 := by
        have := h_ne_zero_1238 i
        rw [hi] at this
        exact (mul_eq_zero.mp this).resolve_left (hB0 i)
      have hL : P.der_117 u = 0 := by
        unfold Pair.der_117
        exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hu0]
      rw [hL]
      exact ⟨0, 1, bounded_zero_1 _, bounded_of_variable_or_constant _, by simp, by simp⟩
    · push Not at hz
      set N : Matrix (Fin P.n) (Fin P.n) (MvPolynomial (Fin (P.M + 1)) ℤ) :=
        Matrix.of fun i j => B i * clear_denominators_substitution den (num j) (A i) - A i * clear_denominators_substitution den (num j) (B i)
        with h_arg_2983
      set q : Fin P.n → MvPolynomial (Fin (P.M + 1)) ℤ := fun i => B i * (∏ b, den b) * A i
        with h_arg_8980
      have tan_101 : ∀ i, aeval P.x (q i) ≠ 0 := fun i => by
        simp only [h_arg_8980, map_mul]
        exact mul_ne_zero (mul_ne_zero (hB0 i) h_ne_zero_829) (hz i)
      have hentry : ∀ i j, P.aev_100 j (u i) / u i = (aeval P.x (q i))⁻¹ * aeval P.x (N i j) := by
        intro i j
        obtain ⟨-, -, h1⟩ := hderiv (u i) j (A i) (B i) (hA i) (hB i) (h_ne_zero_1238 i)
        have hui : u i ≠ 0 := by
          intro h0
          apply hz i
          rw [← h_ne_zero_1238 i, h0, mul_zero]
        have h_le_8091 := h_ne_zero_1238 i
        have hBi := hB0 i
        simp only [h_arg_2983, h_arg_8980, Matrix.of_apply, map_mul] at h1 ⊢
        rw [← h1, ← h_le_8091]
        field_simp
      have hL : P.der_117 u =
          (∏ i, (aeval P.x (q i))⁻¹) * (N.map (aeval P.x)).det := by
        rw [← Matrix.det_mul_column]
        unfold Pair.der_117
        congr 1
        ext i j
        simp [hentry]
      refine ⟨N.det, ∏ i, q i, ?_, ?_, ?_, ?_⟩
      · have h_le_2509 : ∀ i j, Bounded_1
            (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (N i j) :=
          fun i j => (hderiv (u i) j (A i) (B i) (hA i) (hB i) (h_ne_zero_1238 i)).1
        refine effective_form_bound_mono ?_ (bounded_det_2 N h_le_2509)
        rw [Fintype.card_fin]
        have := Nat.mul_le_mul hn (Nat.add_le_add_left hn
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)))
        omega
      · have hqb : ∀ i ∈ (Finset.univ : Finset (Fin P.n)), Bounded_1
            (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (q i) := by
          intro i _
          have hΔ := (bounded_sum_and_prod Finset.univ den fun b _ =>
            (bounded_rename_of_le (bounded_pderiv_3 (hRb b) none) _ :
              Bounded_1 (2 * (g + 1) ^ 2) (den b))).2
          rw [Finset.card_univ, Fintype.card_fin] at hΔ
          refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (hB i) hΔ) (hA i))
          omega
        refine effective_form_bound_mono ?_ (bounded_sum_and_prod _ _ hqb).2
        rw [Finset.card_univ, Fintype.card_fin]
        have := Nat.mul_le_mul_right
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) hn
        have := Nat.mul_le_mul_left (P.M + 1) (Nat.le_add_right
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (P.M + 1))
        omega
      · rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => tan_101 i
      · rw [hL, map_prod, AlgHom.map_det, ← mul_assoc, ← Finset.prod_mul_distrib,
          Finset.prod_eq_one (fun i _ => mul_inv_cancel₀ (tan_101 i)), one_mul]
        rfl

end w_arith.V.CoprimeSumHypotheses
