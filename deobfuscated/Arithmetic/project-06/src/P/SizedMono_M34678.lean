module
public import P.FiniteIndexData_M81242
public import P.EvalSmulOfHomogeneousTernary_M68537
public import P.PolynomialSystemCondition_M68602
public import P.EffectiveFormBoundMono_M77993
public import P.CoefficientHeightMonomialLe_M81379
public import P.FactorialPowLeExp_M50398

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition bounded_integral_polynomial coefficient_height)
open Fintype (card)

namespace absolute_integrability_condition
open PolynomialScaling

variable {K μ : Type} [Field K] [CharZero K]

def gram_form_eq_quadratic_of_sum {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) : K := ∑ m, (A i m : K) * y m

def extend_atlas_at_index {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (i : ι) : MvPolynomial μ ℤ := ∑ m, C (A i m) * X m

omit [CharZero K] in
theorem aeval_atlas_coordinate {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) :
    aeval y (extend_atlas_at_index A i) = gram_form_eq_quadratic_of_sum A y i := by
  simp [extend_atlas_at_index, gram_form_eq_quadratic_of_sum, map_sum]

theorem integral_of_mem_adjoin_integral {ι : Type} {S : Subalgebra ℚ K} {w : ι → K} (hw : ∀ i, IsIntegral S (w i)) {x : K}
    (hx : x ∈ Algebra.adjoin ℚ (Set.range w)) : IsIntegral S x := by
  have hle : Algebra.adjoin ℚ (Set.range w) ≤ (integralClosure S K).restrictScalars ℚ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact (mem_integralClosure_iff S K).2 (hw i)
  exact (mem_integralClosure_iff S K).1 (hle hx)

theorem exists_common_homogeneous_denominator [Fintype μ] (y : μ → K) (D : ℕ)
    (hrel : ∀ (ι : Type) [Fintype ι] (A : ι → μ → ℤ), card ι ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ card μ) →
      ¬ AlgebraicIndependent ℚ (gram_form_eq_quadratic_of_sum A y) → ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧
        P.totalDegree ≤ D ∧ aeval (fun o : Option {i // i ≠ j} => o.elim (gram_form_eq_quadratic_of_sum A y j) fun i => gram_form_eq_quadratic_of_sum A y i) P = 0) :
    ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
      AlgebraicIndependent ℚ (gram_form_eq_quadratic_of_sum A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (gram_form_eq_quadratic_of_sum A y))) (y m) := by
  classical
  suffices key : ∀ (n : ℕ) (A : Fin n → μ → ℤ), n ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ (card μ - n)) →
      (∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (gram_form_eq_quadratic_of_sum A y))) (y m)) →
      ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
        AlgebraicIndependent ℚ (gram_form_eq_quadratic_of_sum A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (gram_form_eq_quadratic_of_sum A y))) (y m) by
    let e := Fintype.equivFin μ
    refine key (card μ) (fun i m => if e.symm i = m then 1 else 0) le_rfl (fun i m => ?_) (fun m => ?_)
    · split_ifs <;> simp
    · refine w_arith.V.EffectiveForm_1.Pol_100.bounded_linear_noether_normalization.is_integral_of_mem_subalgebra_3 (Algebra.subset_adjoin ⟨e m, ?_⟩)
      simp [gram_form_eq_quadratic_of_sum]
  intro n
  induction n with
  | zero =>
    intro A _ _ hint
    exact ⟨0, A, Nat.zero_le _, fun i => i.elim0, algebraicIndependent_empty_type, hint⟩
  | succ n ih =>
    intro A hn hA hint
    have ten_101 : ∀ k, k ≤ card μ → ((D : ℤ) + 1) ^ (card μ - k) ≤ (D + 1) ^ card μ := fun k _ =>
      pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)
    by_cases hind : AlgebraicIndependent ℚ (gram_form_eq_quadratic_of_sum A y)
    · exact ⟨n + 1, A, hn, fun i m => (hA i m).trans (ten_101 _ hn), hind, hint⟩
    obtain ⟨j, P, hP0, h_loc_22298, hPe⟩ :=
      hrel (Fin (n + 1)) A (by simpa using hn) (fun i m => (hA i m).trans (ten_101 _ hn)) hind
    obtain ⟨c, h_ne_zero_817, hc⟩ := w_arith.V.EffectiveForm_1.Pol_100.integral_polynomial_condition_28 w_arith.V.EffectiveForm_1.Pol_100.polynomial_system_condition_39 ℚ K
      {i // i ≠ j} (gram_form_eq_quadratic_of_sum A y j) (fun i => gram_form_eq_quadratic_of_sum A y i) P D hP0 h_loc_22298 hPe
    have hcard : card {i : Fin (n + 1) // i ≠ j} = n := by simp [Fintype.card_subtype_compl]
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ j} := (Fintype.equivFinOfCardEq hcard).symm
    let A' : Fin n → μ → ℤ := fun k m => A (e k) m - c (e k) * A j m
    have complex_function_pairing : ∀ k, gram_form_eq_quadratic_of_sum A' y k = gram_form_eq_quadratic_of_sum A y (e k) - (c (e k) : K) * gram_form_eq_quadratic_of_sum A y j := by
      intro k
      simp only [gram_form_eq_quadratic_of_sum, A', Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    refine ih A' (by omega) (fun k m => ?_) (fun m => ?_)
    · have h1 := hA (e k) m
      have h2 := hA j m
      have hc' : (c (e k) : ℤ) ≤ D := by exact_mod_cast h_ne_zero_817 _
      rw [show card μ - n = (card μ - (n + 1)) + 1 by omega, pow_succ]
      calc |A (e k) m - c (e k) * A j m| ≤ |A (e k) m| + |(c (e k) : ℤ) * A j m| := abs_sub _ _
        _ = |A (e k) m| + c (e k) * |A j m| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ ((D : ℤ) + 1) ^ (card μ - (n + 1)) + D * ((D : ℤ) + 1) ^ (card μ - (n + 1)) :=
          add_le_add h1 (mul_le_mul hc' h2 (abs_nonneg _) (Nat.cast_nonneg _))
        _ = ((D : ℤ) + 1) ^ (card μ - (n + 1)) * (D + 1) := by ring
    · have h_loc_4613 : Set.range (gram_form_eq_quadratic_of_sum A' y) =
          Set.range fun i : {i // i ≠ j} => gram_form_eq_quadratic_of_sum A y i - (c i : K) * gram_form_eq_quadratic_of_sum A y j := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨e k, (complex_function_pairing k).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨e.symm i, by rw [complex_function_pairing]; simp⟩
      have hj : IsIntegral (Algebra.adjoin ℚ (Set.range (gram_form_eq_quadratic_of_sum A' y))) (gram_form_eq_quadratic_of_sum A y j) := by
        rw [h_loc_4613]
        exact hc
      have szp_100 : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range (gram_form_eq_quadratic_of_sum A' y))) (gram_form_eq_quadratic_of_sum A y i) := by
        intro i
        by_cases hij : i = j
        · subst hij
          exact hj
        · have hi : gram_form_eq_quadratic_of_sum A y i = gram_form_eq_quadratic_of_sum A' y (e.symm ⟨i, hij⟩) + (c ⟨i, hij⟩ : K) * gram_form_eq_quadratic_of_sum A y j := by
            rw [complex_function_pairing]
            simp
          rw [hi]
          refine (w_arith.V.EffectiveForm_1.Pol_100.bounded_linear_noether_normalization.is_integral_of_mem_subalgebra_3
            (Algebra.subset_adjoin (Set.mem_range_self _))).add (IsIntegral.mul ?_ hj)
          exact w_arith.V.EffectiveForm_1.Pol_100.bounded_linear_noether_normalization.is_integral_of_mem_subalgebra_3 (natCast_mem _ _)
      exact w_arith.V.EffectiveForm_1.Pol_100.bounded_linear_noether_normalization.is_integral_of_subalgebra_inclusion_2
        (fun x hx => integral_of_mem_adjoin_integral szp_100 hx) (hint m)

theorem exists_independent_subset_with_algebraic_element_1 {ι : Type} [Fintype ι] (w : ι → K) (hw : ¬ AlgebraicIndependent ℚ w) :
    ∃ (j : ι) (S : Finset ι), j ∉ S ∧ AlgebraicIndependent ℚ (fun i : S => w i) ∧
      IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : S => w i)) (w j) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset ι)).filter fun S : Finset ι => AlgebraicIndependent ℚ (fun i : S => w i))
    Finset.card ⟨(∅ : Finset ι), Finset.mem_filter.2 ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hw (hS.comp (fun i => (⟨i, h i⟩ : S)) fun i i' hii => by simpa using congrArg Subtype.val hii)
  refine ⟨j, S, hj, hS, ?_⟩
  by_contra trace_bound_of_entry_bounds
  have h_loc_20420 := (hS.option_iff_transcendental (w j)).2 trace_bound_of_entry_bounds
  have combine_arithmetic_bounds : ∀ i : (insert j S : Finset ι), (i : ι) ∉ S → (i : ι) = j := fun i h => by
    rcases Finset.mem_insert.1 i.2 with h1 | h1
    · exact h1
    · exact absurd h1 h
  let f : ↥(insert j S) → Option S := fun i => if h : (i : ι) ∈ S then some ⟨i, h⟩ else none
  have hf : Function.Injective f := by
    intro i i' hii
    by_cases h : (i : ι) ∈ S
    · by_cases h' : (i' : ι) ∈ S
      · simp only [f, h, h', ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hii
        exact Subtype.ext hii
      · simp [f, h, h'] at hii
    · by_cases h' : (i' : ι) ∈ S
      · simp [f, h, h'] at hii
      · exact Subtype.ext ((combine_arithmetic_bounds i h).trans (combine_arithmetic_bounds i' h').symm)
  have h_mem_1598 : AlgebraicIndependent ℚ (fun i : (insert j S : Finset ι) => w i) := by
    convert h_loc_20420.comp f hf using 1
    funext i
    simp only [Function.comp, f]
    split_ifs with h
    · rfl
    · simp [combine_arithmetic_bounds i h]
  have := hmax _ h_mem_1598
  rw [Finset.card_insert_of_notMem hj] at this
  omega

theorem sized_mono {X L L' : ℕ} {σ R : Type} [CommRing R] {y : σ → R} {f : R} (hX : 2 ≤ X) (hL : L ≤ L')
    (h : Sized_1 X L y f) : Sized_1 X L' y f := by
  obtain ⟨P, hP0, hP, hPe⟩ := h
  refine ⟨P, hP0, (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 _ X _ _ P P hX).1 hP ?_, hPe⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL)

theorem bivariate_total_degree_map_le {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem atlas_coordinate_bound [Fintype μ] {ι : Type} (A : ι → μ → ℤ) {M X b : ℕ} (hb : 1 ≤ b) (hA : ∀ i m, |A i m| ≤ M)
    (hM : card μ * M ≤ X ^ b) (i : ι) : projective_point_field_condition X b (extend_atlas_at_index A i) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    rw [C_mul_X_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simpa using hb)
  · refine le_trans (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_sum_le_2 _ _) (le_trans ?_ hM)
    calc ∑ m, coefficient_height (C (A i m) * MvPolynomial.X m : MvPolynomial μ ℤ) = ∑ m, (A i m).natAbs := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [C_mul_X_eq_monomial, w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_monomial_le]
      _ ≤ ∑ _m : μ, M := Finset.sum_le_sum fun m _ => by
          have := hA i m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
      _ = card μ * M := by simp

theorem sized_evaluation_bound (hS : absolute_value_integrality_condition_1) {a X L s : ℕ} [Fintype μ] {ι : Type} (T : Fin s → K) (y : μ → K)
    (A : ι → μ → ℤ) (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X)
    (hμ : card μ ≤ a) (hy : ∀ m, Sized_1 X L T (y m)) (hA : ∀ i m, |A i m| ≤ M) (hM : card μ * M ≤ X ^ size L)
    (i : ι) : Sized_1 X (L + submodule_dimension_bound_of_span a 1) T (gram_form_eq_quadratic_of_sum A y i) := by
  have h_le_8774 : card μ ≤ 2 ^ a := hμ.trans Nat.lt_two_pow_self.le
  have hL : 1 ≤ size L := Nat.one_le_two_pow
  rw [← aeval_atlas_coordinate]
  exact (hS a X L s K μ T y hT hs h_ne_zero_72 hX h_le_8774 hy).1 _ (atlas_coordinate_bound A hL hA hM i)

theorem sized_family_bound (hS : absolute_value_integrality_condition_1) {a X L s : ℕ} [Fintype μ] (T : Fin s → K) (y : μ → K)
    (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) (hμ : card μ ≤ a)
    (hy : ∀ m, Sized_1 X L T (y m)) (hM : card μ * M ≤ X ^ size L) (ι : Type) [Fintype ι] (A : ι → μ → ℤ)
    (hι : card ι ≤ card μ) (hA : ∀ i m, |A i m| ≤ M) (h_linIndep_45 : ¬ AlgebraicIndependent ℚ (gram_form_eq_quadratic_of_sum A y)) :
    ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧ P.totalDegree ≤ size (L + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 1) ∧
      aeval (fun o : Option {i // i ≠ j} => o.elim (gram_form_eq_quadratic_of_sum A y j) fun i => gram_form_eq_quadratic_of_sum A y i) P = 0 := by
  classical
  obtain ⟨j, S, h_mem_2158, hind, halg⟩ := exists_independent_subset_with_algebraic_element_1 (gram_form_eq_quadratic_of_sum A y) h_linIndep_45
  have hw : ∀ i, Sized_1 X (L + submodule_dimension_bound_of_span a 1) T (gram_form_eq_quadratic_of_sum A y i) := sized_evaluation_bound hS T y A M hT hs h_ne_zero_72 hX hμ hy hA hM
  have hS2 : card S ≤ 2 ^ a := by
    calc card S ≤ card ι := Fintype.card_subtype_le _
      _ ≤ a := hι.trans hμ
      _ ≤ 2 ^ a := Nat.lt_two_pow_self.le
  obtain ⟨P, hP0, hPs, hPe⟩ := (hS a X (L + submodule_dimension_bound_of_span a 1) s K S T (fun i : S => gram_form_eq_quadratic_of_sum A y i) hT hs
    (h_ne_zero_72.trans (Nat.le_add_right _ _)) hX hS2 fun i => hw i).2 (gram_form_eq_quadratic_of_sum A y j) (hw j) hind halg
  let g : S → {i // i ≠ j} := fun i => ⟨i, fun h => h_mem_2158 (h ▸ i.2)⟩
  have hg : Function.Injective g := fun i i' h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨j, rename (Option.map g) (MvPolynomial.map (algebraMap ℤ ℚ) P), ?_, ?_, ?_⟩
  · intro h
    apply hP0
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) P = 0 :=
      rename_injective _ (Option.map_injective hg) (by rw [h, map_zero])
    exact map_injective _ (RingHom.injective_int _) (by rw [h1, map_zero])
  · exact (totalDegree_rename_le _ _).trans ((bivariate_total_degree_map_le _ _).trans hPs.1)
  · rw [aeval_rename, aeval_map_algebraMap]
    have hcomp : ((fun o : Option {i // i ≠ j} => o.elim (gram_form_eq_quadratic_of_sum A y j) fun i => gram_form_eq_quadratic_of_sum A y i) ∘ Option.map g) =
        fun o : Option S => o.elim (gram_form_eq_quadratic_of_sum A y j) fun i => gram_form_eq_quadratic_of_sum A y i := by
      funext o
      cases o <;> rfl
    rw [hcomp]
    exact hPe

omit [CharZero K] in
theorem eval_two_option_equiv_left_eq_aeval_1 {R : Type} [CommRing R] [Algebra R K] {r : ℕ} (b : K) (z : Fin r → K)
    (V : MvPolynomial (Option (Fin r)) R) :
    (optionEquivLeft R (Fin r) V).eval₂ (aeval z).toRingHom b = aeval (fun o : Option (Fin r) => o.elim b z) V := by
  have key : (Polynomial.eval₂RingHom (aeval z).toRingHom b).comp
      (optionEquivLeft R (Fin r)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin r) => o.elim b z)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin r)) R →+* K => g V) key

theorem option_equiv_left_map_1 {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (V : MvPolynomial (Option σ) R) :
    (optionEquivLeft R σ V).map (MvPolynomial.map f) = optionEquivLeft S σ (MvPolynomial.map f V) := by
  have key : (Polynomial.mapRingHom (MvPolynomial.map f)).comp (optionEquivLeft R σ).toRingEquiv.toRingHom =
      (optionEquivLeft S σ).toRingEquiv.toRingHom.comp (MvPolynomial.map f) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ S) => g V) key

theorem sum_option_exponents_1 {σ : Type} (d : σ →₀ ℕ) (k : ℕ) :
    ((d.optionElim k).sum fun _ e => e) = k + d.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

theorem option_degree_and_coeff_condition {σ : Type} {X e : ℕ} (V : MvPolynomial (Option σ) ℤ) (hV : projective_point_field_condition X e V) :
    (optionEquivLeft ℤ σ V).natDegree ≤ e ∧ ∀ k, projective_point_field_condition X e ((optionEquivLeft ℤ σ V).coeff k) := by
  classical
  have hcoeff : ∀ k d, ((optionEquivLeft ℤ σ V).coeff k).coeff d = V.coeff (d.optionElim k) :=
    fun k d => optionEquivLeft_coeff_coeff ℤ V k d
  have exists_weighted_homogeneous_monic_relation : ∀ (k : ℕ) (d : σ →₀ ℕ), V.coeff (d.optionElim k) ≠ 0 → k + (d.sum fun _ e => e) ≤ e := fun k d h =>
    (sum_option_exponents_1 d k).symm.le.trans ((le_totalDegree (mem_support_iff.mpr h)).trans hV.1)
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun k => ⟨?_, ?_⟩⟩
  · by_contra eva_108
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp eva_108
    have := exists_weighted_homogeneous_monic_relation k d (by rw [← hcoeff]; exact hd)
    omega
  · refine Finset.sup_le fun d hd => ?_
    have := exists_weighted_homogeneous_monic_relation k d (by rw [← hcoeff]; exact mem_support_iff.mp hd)
    omega
  · refine le_trans ?_ hV.2
    unfold coefficient_height
    have himage : ∑ d ∈ ((optionEquivLeft ℤ σ V).coeff k).support, (((optionEquivLeft ℤ σ V).coeff k).coeff d).natAbs =
        ∑ c ∈ ((optionEquivLeft ℤ σ V).coeff k).support.image (fun d : σ →₀ ℕ => d.optionElim k),
          (V.coeff c).natAbs := by
      rw [Finset.sum_image fun d₁ _ d₂ _ h => by simpa using congrArg Finsupp.some h]
      exact Finset.sum_congr rfl fun d _ => by rw [hcoeff]
    rw [himage]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [mem_support_iff, ← hcoeff]
    exact mem_support_iff.mp hd

theorem exists_polynomial_witness_of_aeval_zero {r : ℕ} (z : Fin r → K) (b : K) (hz : AlgebraicIndependent ℚ z)
    (hb : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim b z) P = 0) :
    ∃ W : MvPolynomial (Option (Fin r)) ℚ, W ∣ P ∧ (optionEquivLeft ℚ (Fin r) W).Monic ∧
      aeval (fun o : Option (Fin r) => o.elim b z) W = 0 := by
  let : Algebra (MvPolynomial (Fin r) ℚ) K := (aeval z).toRingHom.toAlgebra
  have halg : algebraMap (MvPolynomial (Fin r) ℚ) K = (aeval z).toRingHom := rfl
  have : FaithfulSMul (MvPolynomial (Fin r) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).mpr (by rw [halg]; exact hz)
  have hmem : ∀ f : MvPolynomial (Fin r) ℚ, aeval z f ∈ Algebra.adjoin ℚ (Set.range z) := fun f => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  let g : MvPolynomial (Fin r) ℚ →+* Algebra.adjoin ℚ (Set.range z) := (aeval z).toRingHom.codRestrict _ hmem
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact ⟨f, rfl⟩
  have hcomp : (algebraMap (Algebra.adjoin ℚ (Set.range z)) K).comp g = algebraMap (MvPolynomial (Fin r) ℚ) K :=
    RingHom.ext fun _ => rfl
  have hint : IsIntegral (MvPolynomial (Fin r) ℚ) b := by
    obtain ⟨p, projection_intertwines_matrix, hp⟩ := hb
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.map_surjective g hg p) projection_intertwines_matrix
    refine ⟨q, hqm, ?_⟩
    rw [← hcomp, ← Polynomial.eval₂_map, hq, hp]
  have scaled_root_bound : Polynomial.aeval b (optionEquivLeft ℚ (Fin r) P) = 0 := by
    rw [Polynomial.aeval_def, halg, eval_two_option_equiv_left_eq_aeval_1, hP]
  refine ⟨(optionEquivLeft ℚ (Fin r)).symm (minpoly (MvPolynomial (Fin r) ℚ) b), ?_, ?_, ?_⟩
  · have := map_dvd (optionEquivLeft ℚ (Fin r)).symm (minpoly.isIntegrallyClosed_dvd hint scaled_root_bound)
    simpa using this
  · simpa using minpoly.monic hint
  · rw [← eval_two_option_equiv_left_eq_aeval_1, AlgEquiv.apply_symm_apply, ← halg, ← Polynomial.aeval_def, minpoly.aeval]

end absolute_integrability_condition

open absolute_integrability_condition PolynomialScaling in
theorem absolute_integrability_condition_holds : absolute_integrability_condition := by
  intro h_arg_7129 hFH hS a X L s K μ _ _ _ T y b hT hs h_ne_zero_72 hX hμ hy hb hint
  classical
  set L₀ := L + submodule_dimension_bound_of_span a 2 with h_lt_952
  set D := size (L₀ + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 1) with hD
  have h_le_3793 : a ≤ L₀ := le_trans h_ne_zero_72 (Nat.le_add_right _ _)
  have hy₀ : ∀ m, Sized_1 X L₀ T (y m) := fun m => sized_mono hX (Nat.le_add_right _ _) (hy m)
  have hM : card μ * (D + 1) ^ card μ ≤ X ^ size L₀ := genus_power_bound_1 hX hμ
  obtain ⟨r, A, hr, hA, hind, h_loc_2761⟩ := exists_common_homogeneous_denominator y D (fun ι _ A hι hA h_linIndep_45 =>
    sized_family_bound hS T y ((D + 1) ^ card μ) hT hs h_le_3793 hX hμ hy₀ hM ι A hι hA h_linIndep_45)
  set z := gram_form_eq_quadratic_of_sum A y with hz
  have hbz : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b :=
    w_arith.V.EffectiveForm_1.Pol_100.bounded_linear_noether_normalization.is_integral_of_subalgebra_inclusion_2 (fun x hx => integral_of_mem_adjoin_integral h_loc_2761 hx) hint
  have hzs : ∀ i, Sized_1 X (L₀ + submodule_dimension_bound_of_span a 1) T (z i) := fun i => sized_evaluation_bound hS T y A _ hT hs h_le_3793 hX hμ hy₀ hA hM i
  have h_le_6559 : card (Fin r) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (hr.trans hμ).trans (Nat.lt_two_pow_self).le
  obtain ⟨compatible_residue_maps, h_loc_6482, h_arg_1712, hPz⟩ := (hS a X (L₀ + submodule_dimension_bound_of_span a 1) s K (Fin r) T z hT hs (h_le_3793.trans (Nat.le_add_right _ _))
    hX h_le_6559 hzs).2 b (sized_mono hX (by omega) hb) hind hbz.isAlgebraic
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
  set MapComplexityBound := MvPolynomial.map (Int.castRingHom ℚ) compatible_residue_maps with h_arg_2785
  have h_loc_22002 : ∀ (σ : Type), Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
    fun σ => MvPolynomial.map_injective (σ := σ) (Int.castRingHom ℚ) Int.cast_injective
  have h_ne_zero_98 : MapComplexityBound ≠ 0 := fun h => h_loc_6482 (h_loc_22002 _ (by rw [← h_arg_2785, h, map_zero]))
  have h_loc_3991 : aeval (fun o : Option (Fin r) => o.elim b z) MapComplexityBound = 0 := by
    rw [h_arg_2785, hcast, MvPolynomial.aeval_map_algebraMap, hPz]
  obtain ⟨W, h_inj_58, h_loc_23711, hW⟩ := exists_polynomial_witness_of_aeval_zero z b hind hbz MapComplexityBound h_loc_3991
  have polynomial_condition_6 : ∃ α, W.coeff α = 1 := by
    refine ⟨(0 : Fin r →₀ ℕ).optionElim (optionEquivLeft ℚ (Fin r) W).natDegree, ?_⟩
    rw [← optionEquivLeft_coeff_coeff, h_loc_23711.coeff_natDegree]
    simp
  have h_le_7676 : MapComplexityBound.totalDegree ≤ D := (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans h_arg_1712.1
  have h_le_1 : W.totalDegree ≤ D := by
    obtain ⟨V, hV⟩ := h_inj_58
    have h_ne_zero_699 : W ≠ 0 := by rintro rfl; exact h_ne_zero_98 (by rw [hV, zero_mul])
    have hV0 : V ≠ 0 := by rintro rfl; exact h_ne_zero_98 (by rw [hV, mul_zero])
    have := MvPolynomial.totalDegree_mul_of_isDomain h_ne_zero_699 hV0
    rw [← hV] at this
    omega
  have h_le_3053 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_le_6535 : ∀ α, AbcStatement_1.ht (MapComplexityBound.coeff α) ≤ D * Real.log X := by
    intro α
    rw [h_arg_2785, MvPolynomial.coeff_map, eq_intCast]
    have hle : (compatible_residue_maps.coeff α).natAbs ≤ X ^ D := by
      refine le_trans ?_ h_arg_1712.2
      by_cases hα : α ∈ compatible_residue_maps.support
      · exact Finset.single_le_sum (f := fun β => (compatible_residue_maps.coeff β).natAbs) (fun _ _ => Nat.zero_le _) hα
      · simp [MvPolynomial.notMem_support_iff.mp hα]
    refine (height_int_cast_le_log _ _ (Nat.one_le_pow _ _ (by omega)) hle).trans (le_of_eq ?_)
    rw [Nat.cast_pow, Real.log_pow]
  have hcard : card (Option (Fin r)) ≤ 2 * a + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have h_le_3290 := hFH a D ℚ (Option (Fin r)) MapComplexityBound W (D * Real.log X) hcard h_ne_zero_98 h_le_7676 h_le_6535 h_inj_58 polynomial_condition_6
  generalize hG : (CoprimeSumHypotheses.power_growth_bound a)^[81] = G at h_le_3290
  have h_loc_1919 : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81) := by
    intro b
    rw [← hG]
    exact (h_arg_7129 a).2.1 81 b
  have h_ne_zero_173 : 0 ≤ (G D : ℝ) * (1 + D * Real.log X) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := mul_nonneg (Nat.cast_nonneg D) h_le_3053; linarith)
  obtain ⟨N, vanishing_order_transform, hN, h_loc_23649, h_arg_1840, h_arg_10961⟩ := exists_integral_vanishing_transform W (a + 1) D _ h_ne_zero_173
    (by rw [Fintype.card_option, Fintype.card_fin]; omega) h_le_1 h_le_3290
  set e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2) with he
  have level_ne_one : coefficient_height vanishing_order_transform ≤ X ^ e := by
    have h1 := exp_height_le_power hX ((D + 1) ^ (a + 1)) (G D) D _ le_rfl
    have h2 : (coefficient_height vanishing_order_transform : ℝ) ≤ (X : ℝ) ^ e := by
      refine h_arg_10961.trans (le_of_eq_of_le ?_ h1)
      push_cast
      ring_nf
    exact_mod_cast h2
  have hfin := fac_100 G h_ne_zero_72 h_loc_1919
  have h_loc_25217 : projective_point_field_condition X e vanishing_order_transform := ⟨h_arg_1840.trans hfin.1, level_ne_one⟩
  set Q := optionEquivLeft ℤ (Fin r) vanishing_order_transform with h_loc_22225
  set ψ := (aeval (extend_atlas_at_index A) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] MvPolynomial μ ℤ).toRingHom with hψ
  have hQ : Q.map (MvPolynomial.map (Int.castRingHom ℚ)) =
      Polynomial.C (C (N : ℚ)) * optionEquivLeft ℚ (Fin r) W := by
    rw [h_loc_22225, option_equiv_left_map_1, h_loc_23649, map_mul, optionEquivLeft_C]
  have h_loc_6875 : Q.leadingCoeff = C (N : ℤ) := by
    apply h_loc_22002 (Fin r)
    rw [← Polynomial.leadingCoeff_map_of_injective (h_loc_22002 (Fin r)), hQ, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, h_loc_23711.leadingCoeff, mul_one, MvPolynomial.map_C]
    simp
  have h_loc_974 : ψ (C (N : ℤ)) = C (N : ℤ) := by
    rw [hψ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, MvPolynomial.algebraMap_eq]
  have h_le_1955 : (C (N : ℤ) : MvPolynomial μ ℤ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact_mod_cast hN.ne'
  have hB : e ≤ size (L + submodule_dimension_bound_of_span a 3) := le_trans (Nat.le_add_right _ _) hfin.2
  obtain ⟨h_le_3407, one_sub_commutes_ad⟩ := option_degree_and_coeff_condition vanishing_order_transform h_loc_25217
  refine ⟨Q.map ψ, N, hN, ?_, ⟨(Polynomial.natDegree_map_le).trans (h_le_3407.trans hB), fun k => ?_⟩, ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [h_loc_6875, h_loc_974]; exact h_le_1955), h_loc_6875, h_loc_974]
  · rw [Polynomial.coeff_map]
    have hsub := (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 (Fin r) X e (size L₀) (Q.coeff k) (Q.coeff k) hX).2.2.2.2.2 μ (extend_atlas_at_index A) (one_sub_commutes_ad k)
      (atlas_coordinate_bound A Nat.one_le_two_pow hA hM)
    exact (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 μ X _ _ _ 0 hX).1 hsub hfin.2
  · have hcomp : (aeval y).toRingHom.comp ψ = (aeval z).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
      · simp [hψ]
      · simp [hψ, aeval_atlas_coordinate, hz]
    rw [Polynomial.eval₂_map, hcomp, eval_two_option_equiv_left_eq_aeval_1, ← MvPolynomial.aeval_map_algebraMap ℚ, ← hcast, h_loc_23649,
      map_mul, hW, mul_zero]

end w_arith.V.number_field_polynomial_2
