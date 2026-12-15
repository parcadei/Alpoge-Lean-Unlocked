module
public import P.AdmissibleMultiIndex_M34581
public import P.NumberFieldPolynomialConditionHolds_M23946
public import P.CoefficientHeightMonomialLe_M81379
public import P.IntermediateIntegralityConditionHolds_M27869

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1 w_arith.V.ValuationIntegralityCriterion System
open Fintype (card)

namespace has_local_solution

variable {S : System} (lead : S.B → S.σ)

def exists_realization_with_prescribed_basis : S.IndependentTriple lead ⊕ S.ν → S.σ ⊕ S.ν := Sum.map Subtype.val id

def exists_nonzero_integer_specialization : S.σ ⊕ S.ν → MvPolynomial (S.IndependentTriple lead ⊕ S.ν) ℤ
  | .inl s => if h : lead (S.β (.inl s)) ≠ s then X (.inl ⟨s, h⟩) else 1
  | .inr j => X (.inr j)

theorem pderiv_specialization_eq_indicator (m : S.IndependentTriple lead ⊕ S.ν) (o : S.σ ⊕ S.ν) :
    pderiv m (exists_nonzero_integer_specialization lead o) = if o = exists_realization_with_prescribed_basis lead m then 1 else 0 := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [exists_nonzero_integer_specialization, dite_eq_left_of_eq_true (eq_true h), pderiv_X, Pi.single_apply]
      rcases m with t | j <;> simp [exists_realization_with_prescribed_basis, eq_comm, Subtype.ext_iff]
    · simp only [exists_nonzero_integer_specialization, dite_eq_right_of_eq_false (eq_false h), pderiv_one]
      rcases m with t | j
      · have : s ≠ t.1 := fun e => t.2 (e ▸ not_not.mp h)
        simp [exists_realization_with_prescribed_basis, this]
      · simp [exists_realization_with_prescribed_basis]
  · simp only [exists_nonzero_integer_specialization, pderiv_X, Pi.single_apply]
    rcases m with t | j' <;> simp [exists_realization_with_prescribed_basis, eq_comm]

variable {lead}

theorem aeval_reindexed_coordinate {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.leading_coordinate_condition_1 lead x) (o : S.σ ⊕ S.ν) :
    aeval (x ∘ exists_realization_with_prescribed_basis lead) (exists_nonzero_integer_specialization lead o) = x o := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp [exists_nonzero_integer_specialization, h, exists_realization_with_prescribed_basis]
    · have h1 := hn.2 s
      rw [not_not.mp h] at h1
      simp [exists_nonzero_integer_specialization, h, h1]
  · simp [exists_nonzero_integer_specialization, exists_realization_with_prescribed_basis]

theorem aeval_specialization_eq {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.leading_coordinate_condition_1 lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) : aeval (x ∘ exists_realization_with_prescribed_basis lead) (aeval (exists_nonzero_integer_specialization lead) P) = aeval x P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rw [show (fun o => aeval (x ∘ exists_realization_with_prescribed_basis lead) (exists_nonzero_integer_specialization lead o)) = x from funext (aeval_reindexed_coordinate hn)]

theorem aeval_pderiv_specialization_eq {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.leading_coordinate_condition_1 lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) (m : S.IndependentTriple lead ⊕ S.ν) :
    aeval (x ∘ exists_realization_with_prescribed_basis lead) (pderiv m (aeval (exists_nonzero_integer_specialization lead) P)) = aeval x (pderiv (exists_realization_with_prescribed_basis lead m) P) := by
  have h : pderiv m (aeval (exists_nonzero_integer_specialization lead) P) =
      ∑ o, aeval (exists_nonzero_integer_specialization lead) (pderiv o P) * pderiv m (exists_nonzero_integer_specialization lead o) := by
    convert w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.intermediate_integrality_condition_holds _ _ (pderiv m) (exists_nonzero_integer_specialization lead) P <;> congr
  rw [h]
  simp only [pderiv_specialization_eq_indicator, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (exists_realization_with_prescribed_basis lead m)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact aeval_specialization_eq hn _

theorem independent_triple_zero_at_lead {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.CubicSplittingHeightData x v)
    (s : S.IndependentTriple lead) {t : S.σ} (ht : lead (S.β (.inl t)) = t) : v s.1 (.inl t) = 0 := by
  rw [hyp.2.2.1 s.1 t, ite_eq_right_iff]
  rintro rfl
  exact absurd ht s.2

variable (lead) in
theorem sum_basis_eq_sum_of_vanishing {M : Type} [AddCommMonoid M] (f : S.σ ⊕ S.ν → M)
    (hf : ∀ t, lead (S.β (.inl t)) = t → f (.inl t) = 0) : ∑ m, f (exists_realization_with_prescribed_basis lead m) = ∑ o, f o := by
  simp only [Fintype.sum_sum_type, exists_realization_with_prescribed_basis, Sum.map_inl, Sum.map_inr, id]
  congr 1
  have h := Fintype.sum_subtype_add_sum_subtype (fun t => lead (S.β (.inl t)) ≠ t) (fun t => f (.inl t))
  rw [Finset.sum_eq_zero (s := Finset.univ)
    (fun (t : {t // ¬lead (S.β (.inl t)) ≠ t}) _ => hf t.1 (not_not.mp t.2)), add_zero] at h
  exact h

theorem eval_pderiv_specialization_eq_coordinate {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.CubicSplittingHeightData x v)
    (s : S.IndependentTriple lead) (o : S.σ ⊕ S.ν) :
    ∑ m, v s.1 (exists_realization_with_prescribed_basis lead m) * aeval (x ∘ exists_realization_with_prescribed_basis lead) (pderiv m (exists_nonzero_integer_specialization lead o)) = v s.1 o := by
  simp only [pderiv_specialization_eq_indicator, apply_ite (aeval _), map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [sum_basis_eq_sum_of_vanishing lead (fun o' => if o = o' then v s.1 o' else 0) fun t ht => by
    split_ifs <;> simp [independent_triple_zero_at_lead hyp s ht]]
  simp

variable (lead) in
def auxiliary_variable_map (i : S.ν) : MvPolynomial (S.IndependentTriple lead ⊕ S.ν) ℤ := aeval (exists_nonzero_integer_specialization lead) (S.ρ i)

theorem variable_reindex_compatibility {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.CubicSplittingHeightData x v)
    (hn : S.leading_coordinate_condition_1 lead x) :
    Tangent_1 (auxiliary_variable_map lead) (x ∘ exists_realization_with_prescribed_basis lead) fun s m => v s.1 (exists_realization_with_prescribed_basis lead m) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [auxiliary_variable_map, aeval_specialization_eq hn]
    exact hyp.1 i
  · have h : (Matrix.of fun i j => aeval (x ∘ exists_realization_with_prescribed_basis lead) (pderiv (.inr j) (auxiliary_variable_map lead i))) =
        Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [Matrix.of_apply, auxiliary_variable_map, aeval_pderiv_specialization_eq hn]
      rfl
    rw [h]
    exact hyp.2.1
  · simp only [exists_realization_with_prescribed_basis, Sum.map_inl]
    rw [hyp.2.2.1]
    simp [Subtype.ext_iff]
  · simp only [auxiliary_variable_map, aeval_pderiv_specialization_eq hn]
    rw [sum_basis_eq_sum_of_vanishing lead (fun o => v s.1 o * aeval x (pderiv o (S.ρ i))) fun t ht => by
      simp [independent_triple_zero_at_lead hyp s ht]]
    exact hyp.2.2.2 s.1 i

variable (S) in
abbrev PolynomialVariable : Type := (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3

def eval_polynomial_variable {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : PolynomialVariable S) : F :=
  x k.1 / x k.2.1 + ((k.2.2 : ℕ) : F)

variable (lead) in
open Classical in
def independent_variable_polynomial {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : PolynomialVariable S) : MvPolynomial (S.IndependentTriple lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then C ((k.2.2 : ℕ) : ℤ) else exists_nonzero_integer_specialization lead k.1 + C ((k.2.2 : ℕ) : ℤ) * exists_nonzero_integer_specialization lead k.2.1

variable (lead) in
open Classical in
def independent_variable_polynomial_1 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : PolynomialVariable S) : MvPolynomial (S.IndependentTriple lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then 1 else exists_nonzero_integer_specialization lead k.2.1

def triple_variable_value {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (s : S.IndependentTriple lead)
    (k : PolynomialVariable S) : F :=
  (v s.1 k.1 * x k.2.1 - x k.1 * v s.1 k.2.1) / x k.2.1 ^ 2

theorem leading_coordinate_eval {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.leading_coordinate_condition_1 lead x) (k : PolynomialVariable S) :
    aeval (x ∘ exists_realization_with_prescribed_basis lead) (independent_variable_polynomial_1 lead x k) ≠ 0 ∧
      aeval (x ∘ exists_realization_with_prescribed_basis lead) (independent_variable_polynomial_1 lead x k) * eval_polynomial_variable x k = aeval (x ∘ exists_realization_with_prescribed_basis lead) (independent_variable_polynomial lead x k) := by
  by_cases h : x k.2.1 = 0
  · simp [independent_variable_polynomial_1, independent_variable_polynomial, eval_polynomial_variable, h]
  · simp only [independent_variable_polynomial_1, independent_variable_polynomial, eval_polynomial_variable, h, ↓reduceIte, map_add, map_mul, aeval_C, aeval_reindexed_coordinate hn]
    refine ⟨h, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    field_simp

theorem independent_variable_expansion {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.CubicSplittingHeightData x v)
    (hn : S.leading_coordinate_condition_1 lead x) (s : S.IndependentTriple lead) (k : PolynomialVariable S) :
    aeval (x ∘ exists_realization_with_prescribed_basis lead) (independent_variable_polynomial_1 lead x k) * triple_variable_value x v s k =
      ∑ m, v s.1 (exists_realization_with_prescribed_basis lead m) * (aeval (x ∘ exists_realization_with_prescribed_basis lead) (pderiv m (independent_variable_polynomial lead x k)) -
        aeval (x ∘ exists_realization_with_prescribed_basis lead) (pderiv m (independent_variable_polynomial_1 lead x k)) * eval_polynomial_variable x k) := by
  by_cases h : x k.2.1 = 0
  · simp [independent_variable_polynomial_1, independent_variable_polynomial, triple_variable_value, h]
  · have hA := eval_pderiv_specialization_eq_coordinate hyp s k.1
    have hB := eval_pderiv_specialization_eq_coordinate hyp s k.2.1
    simp only [independent_variable_polynomial_1, independent_variable_polynomial, h, ↓reduceIte, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, map_mul, aeval_C, aeval_reindexed_coordinate hn]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have e2 : ∑ m, v s.1 (exists_realization_with_prescribed_basis lead m) * (((k.2.2 : ℕ) : F) *
        aeval (x ∘ exists_realization_with_prescribed_basis lead) (pderiv m (exists_nonzero_integer_specialization lead k.2.1))) = ((k.2.2 : ℕ) : F) * v s.1 k.2.1 := by
      rw [← hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have spe_100 : ∑ m, v s.1 (exists_realization_with_prescribed_basis lead m) * (aeval (x ∘ exists_realization_with_prescribed_basis lead) (pderiv m (exists_nonzero_integer_specialization lead k.2.1)) *
        eval_polynomial_variable x k) = v s.1 k.2.1 * eval_polynomial_variable x k := by
      rw [← hB, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hA, e2, spe_100]
    simp only [triple_variable_value, eval_polynomial_variable]
    field_simp
    ring

variable (lead) in
def frame_triple_variable (k : S.Frame) (t : S.IndependentTriple lead) : PolynomialVariable S := (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)

theorem injective_coordinate_index : Function.Injective (exists_realization_with_prescribed_basis lead) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩

theorem effective_form_bound_mono {ι : Type} {a b : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded_1 a P) (hab : a ≤ b) :
    Bounded_1 b P :=
  (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 ι 2 a b P 0 le_rfl).1 h hab

theorem bounded_int_const {ι : Type} {c : ℤ} (hc : c.natAbs ≤ 2) : Bounded_1 1 (C c : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_C c).trans_le (Nat.zero_le 1), ?_⟩
  change w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (monomial 0 c) ≤ 2 ^ 1
  rw [w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_monomial_le]
  omega

theorem degree_coeff_bound_variable {ι : Type} (i : ι) : Bounded_1 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨by simp, ?_⟩
  change w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (monomial _ 1) ≤ 2 ^ 1
  rw [w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_monomial_le]
  omega

variable (lead) in
theorem specialization_bounded_by_one (o : S.σ ⊕ S.ν) : Bounded_1 1 (exists_nonzero_integer_specialization lead o) := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [exists_nonzero_integer_specialization, dite_eq_left_of_eq_true (eq_true h)]
      exact degree_coeff_bound_variable _
    · simp only [exists_nonzero_integer_specialization, dite_eq_right_of_eq_false (eq_false h)]
      exact bounded_int_const (c := 1) (by norm_num)
  · exact degree_coeff_bound_variable _

theorem bounded_of_card_and_pow_le {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B} {n : ℕ} {P : MvPolynomial ι ℤ}
    (hP : NumberFieldPolynomials_2.projective_point_field_condition β n P) (hι : card ι ≤ n) : Bounded_1 ((n + 1) ^ 2) P := by
  classical
  refine ⟨hP.2.1.trans (by nlinarith), ?_⟩
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ n := fun m hm i =>
    (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.exponent_le_sum_1 m i).trans ((le_totalDegree hm).trans hP.2.1)
  have hcard : P.support.card ≤ (n + 1) ^ n := by
    calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := by
          refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) n, by omega⟩) ?_ ?_
          · intro a _
            exact Finset.mem_univ _
          · intro a ha b hb hab
            ext i
            have h := congrFun hab i
            simp only [Fin.mk.injEq] at h
            rwa [min_eq_left (hle a ha i), min_eq_left (hle b hb i)] at h
      _ = (n + 1) ^ card ι := by simp
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (by omega) hι
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, n := Finset.sum_le_sum fun a _ => hP.2.2 a
    _ = P.support.card * n := by simp
    _ ≤ (n + 1) ^ n * (n + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (n + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (2 ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((n + 1) ^ 2) := by rw [← pow_mul, sq]

theorem log_height_le_sum {F : Type} [Field F] [NumberField F] (euler : projective_number_field_polynomial_condition) (hl : S.valid_leading_assignment lead)
    {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.CubicSplittingHeightData x v) (hn : S.leading_coordinate_condition_1 lead x)
    (o : S.σ ⊕ S.ν) : logHeight₁ (x o) ≤ ∑ b, fib_104 S.β x b := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  refine number_field_polynomial_condition_holds_4 (S.σ ⊕ S.ν) S.B F S.β x 1 ![1, x o] rfl ?_ ?_
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨o, rfl⟩
  · intro l hxl
    by_cases hs : ∃ s, S.β (.inl s) = S.β l
    · obtain ⟨s, hs⟩ := hs
      exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
    · push Not at hs
      exact absurd (euler S F x v hyp l hs) hxl

theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem add_le_prime_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + b ≤ G b ∧ b * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

theorem four_mul_succ_sq_le_window (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · have h : (m + 4) ^ 4 ≤ (m + 4) ^ (m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * (m + 3) ^ 2 ≤ (m + 4) ^ 4 := by
      have a : 4 ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have b : (m + 3) ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e : (m + 4) ^ 4 = (m + 4) ^ 2 * (m + 4) ^ 2 := by ring
      rw [e]
      calc 4 * (m + 3) ^ 2 ≤ 4 ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul (by norm_num) b
        _ ≤ (m + 4) ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul_right _ a
    simpa [add_assoc] using h2.trans h

theorem triple_apply_le_iterate {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (prime_power_window_bounds_1 hG.1) 96 (G^[3] b)

theorem auxiliary_index_card_le {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G (G (4 * (n + 1) ^ 2)) ≤ G' n := by
  have h : 4 * (n + 1) ^ 2 ≤ G n := (four_mul_succ_sq_le_window n).trans (hG.1.2 n)
  exact (hG.1.1 (hG.1.1 h)).trans (triple_apply_le_iterate hG n)

theorem pol_103 {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n) (d : ℕ) :
    G (4 * (n + 1) ^ 2 + d) + G N * d ≤ G' (n + d) := by
  have hm : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
    (by nlinarith : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans
      ((four_mul_succ_sq_le_window (n + d)).trans (hG.1.2 (n + d)))
  have h1 : G (4 * (n + 1) ^ 2 + d) ≤ G (G (n + d)) := hG.1.1 hm
  have h2 : G N * d ≤ G (n + d) * G (n + d) :=
    Nat.mul_le_mul (hG.1.1 (by omega)) ((by omega : d ≤ n + d).trans (prime_power_window_bounds_1 hG.1 _))
  have h3 := (add_le_prime_window hG.1 (G (n + d))).2
  have h4 := (add_le_prime_window hG.1 (G (G (n + d)))).1
  exact (Nat.add_le_add h1 (h2.trans h3)).trans (h4.trans (triple_apply_le_iterate hG _))

end has_local_solution

open has_local_solution in
theorem arithmetic_polynomial_bound_holds_6 : local_solution_of_lift_and_polynomial_data := by
  intro euler G G' hG quot exists_finsupp_finite_place_exponents exists_homogeneous_substitution S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have h_le_796 : card (S.IndependentTriple lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ injective_coordinate_index).trans hn
  have hsize : card (S.IndependentTriple lead ⊕ S.ν) + card (PolynomialVariable S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (PolynomialVariable S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [PolynomialVariable, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_diff_7 : ∀ i, Bounded_1 (4 * (n + 1) ^ 2) (auxiliary_variable_map lead i) := fun i => by
    have h0 := bounded_of_card_and_pow_le (hρ i) hn
    have h1 := (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (exists_nonzero_integer_specialization lead) h0
      (specialization_bounded_by_one lead)
    exact effective_form_bound_mono h1 (by nlinarith)
  have hentry : ∀ k, Bounded_1 (4 * (n + 1) ^ 2) (independent_variable_polynomial lead x k) ∧
      Bounded_1 (4 * (n + 1) ^ 2) (independent_variable_polynomial_1 lead x k) := fun k => by
    have hc : Bounded_1 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.IndependentTriple lead ⊕ S.ν) ℤ) := bounded_int_const (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [independent_variable_polynomial, independent_variable_polynomial_1, h, ↓reduceIte]
      exact ⟨effective_form_bound_mono hc (by omega), effective_form_bound_mono (bounded_int_const (c := 1) (by norm_num)) (by omega)⟩
    · simp only [independent_variable_polynomial, independent_variable_polynomial_1, h, ↓reduceIte]
      have hm := (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (specialization_bounded_by_one lead k.2.1)
      have ha := (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (specialization_bounded_by_one lead k.1) hm
      exact ⟨effective_form_bound_mono ha (by omega), effective_form_bound_mono (specialization_bounded_by_one lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, mat_106⟩ := exists_finsupp_finite_place_exponents S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.IndependentTriple lead) S.ν (PolynomialVariable S) (auxiliary_variable_map lead) (independent_variable_polynomial lead x) (independent_variable_polynomial_1 lead x)
      hsize h_diff_7 hentry F (x ∘ exists_realization_with_prescribed_basis lead) (fun s m => v s.1 (exists_realization_with_prescribed_basis lead m)) (eval_polynomial_variable x) (triple_variable_value x v)
      (variable_reindex_compatibility hyp hnx) (leading_coordinate_eval hnx) (independent_variable_expansion hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (prime_power_window_bounds_1 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := exists_homogeneous_substitution S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (auxiliary_index_card_le hG n), fun α => (hs.2.2 α).trans (auxiliary_index_card_le hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => frame_triple_variable lead (a w)) (fun w => frame_triple_variable lead (b w)) ha hb
    have heq : adelic_height (coordinate_minor (eval_polynomial_variable x) (triple_variable_value x v)) (fun I s => eval_polynomial_variable x (I s))
        (fun w => frame_triple_variable lead (a w)) (fun w => frame_triple_variable lead (b w)) =
        adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, fib_104 S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ exists_realization_with_prescribed_basis lead) l) ≤ n * ∑ b, fib_104 S.β x b := by
      calc _ ≤ ∑ _l : S.IndependentTriple lead ⊕ S.ν, ∑ b, fib_104 S.β x b :=
            Finset.sum_le_sum fun l _ => log_height_le_sum euler hl hyp hnx _
        _ = card (S.IndependentTriple lead ⊕ S.ν) * ∑ b, fib_104 S.β x b := by simp
        _ ≤ n * ∑ b, fib_104 S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_796) hT
    have h_loc_19293 : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, fib_104 S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, fib_104 S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
      apply Real.log_nonneg
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    have hc : ((G (4 * (n + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤
        G' (n + finrank ℚ F) := by
      exact_mod_cast pol_103 hG hn (finrank ℚ F)
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
      nlinarith [(Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)]
    have hne_106 : (0 : ℝ) ≤ G (card (S.σ ⊕ S.ν)) := Nat.cast_nonneg _
    have extension_size_le := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h_loc_19712 := mul_le_mul_of_nonneg_left hd hne_106
    simp only [System.rhs]
    nlinarith

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
