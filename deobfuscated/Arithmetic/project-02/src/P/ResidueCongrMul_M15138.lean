module
public import P.PolynomialSizeBounds_M51912
public import P.EffectiveFormBoundMono_M94007

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.AbsoluteHeight
open NumberField MvPolynomial Module w_arith.V.EffectiveForm_1 Height number_field_valuation_condition_17.PolynomialHomomorphism

section Values
variable {K F γ : Type} [Field K] [Field F]

theorem transfer_of_surjective_reindexing (z : w_arith.V.FieldValuedPoint K F) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [w_arith.V.FieldValuedPoint.val, hx]

theorem residue_congr_mul (z : w_arith.V.FieldValuedPoint K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [transfer_of_surjective_reindexing z (mul_mem ha hb), transfer_of_surjective_reindexing z ha, transfer_of_surjective_reindexing z hb, ← map_mul]
  rfl

theorem place_aeval (z : w_arith.V.FieldValuedPoint K F) {c : γ → K} (hc : ∀ j, c j ∈ z.A) (P : MvPolynomial γ ℤ) :
    aeval c P ∈ z.A ∧ z.val (aeval c P) = aeval (fun j => z.val (c j)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    have hm : (m : K) ∈ z.A := intCast_mem _ m
    refine ⟨by simpa using hm, ?_⟩
    show z.val (aeval c (C m)) = aeval (fun j => z.val (c j)) (C m)
    rw [aeval_C, aeval_C, algebraMap_int_eq, algebraMap_int_eq, eq_intCast, eq_intCast, transfer_of_surjective_reindexing z hm]
    have e : (⟨(m : K), hm⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
    rw [e, map_intCast]
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := hq
    refine ⟨by rw [map_add]; exact add_mem hp1 tangent_size_one_of_height_axioms, ?_⟩
    rw [map_add, map_add, transfer_of_surjective_reindexing z (add_mem hp1 tangent_size_one_of_height_axioms)]
    have e : (⟨aeval c p + aeval c q, add_mem hp1 tangent_size_one_of_height_axioms⟩ : z.A) = ⟨aeval c p, hp1⟩ + ⟨aeval c q, tangent_size_one_of_height_axioms⟩ := rfl
    rw [e, map_add, ← transfer_of_surjective_reindexing z hp1, ← transfer_of_surjective_reindexing z tangent_size_one_of_height_axioms, hp2, rat_norm_inv_two_le_one]
  | mul_X p j hp =>
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨by rw [map_mul, aeval_X]; exact mul_mem hp1 (hc j), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, residue_congr_mul z hp1 (hc j), hp2]

end Values

section MarkedSubalgebraFamily
variable {F : Type} [Field F] [NumberField F]

theorem sum_log_pos_le_finsum (x : F) (V : Finset (FinitePlace F)) :
    ∑ w ∈ V, Real.posLog (w x) ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  have hfin : (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite :=
    (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => by
      simp only [Function.mem_support] at hw
      simp only [Function.mem_mulSupport]
      intro h1
      rw [h1, Real.posLog_one] at hw
      exact hw rfl
  rw [finsum_eq_sum_of_support_subset _ (s := V ∪ hfin.toFinset)
    fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ (hfin.mem_toFinset.2 hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => Real.posLog_nonneg

theorem partial_place_sum_le_log_height (x : F) (V : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v.1 x) + ∑ w ∈ V, Real.posLog (w.1 x) ≤ logHeight₁ x := by
  have h := NumberField.logHeight₁_eq x
  have h2 := sum_log_pos_le_finsum x V
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) + ∑ w ∈ V, Real.posLog (w x) ≤ _
  linarith

end MarkedSubalgebraFamily

theorem prime_power_bound_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (n m : ℕ) :
    ((2 ^ (n + 1) + 1) ^ (n + 1) ^ m) ^ 2 * G n ≤ G^[3] (n + m) := by
  set b := n + m
  have hb := hG.2 b
  have h1 : 2 ^ (n + 1) + 1 ≤ G b := by
    have := Nat.one_le_two_pow (n := n + 1)
    have h3 : 2 ^ (n + 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h4 : 2 ^ (b + 2) ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ 2 (n + 1)] at h3
    omega
  have h2 : (n + 1) ^ m ≤ G b :=
    ((Nat.pow_le_pow_left (by omega : n + 1 ≤ b + 2) m).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hb
  have h_loc_1919 : b < G b := by
    have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    omega
  have hN : (2 ^ (n + 1) + 1) ^ (n + 1) ^ m ≤ G (G b) :=
    calc (2 ^ (n + 1) + 1) ^ (n + 1) ^ m ≤ G b ^ G b :=
          (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
      _ ≤ (G b + 2) ^ (G b + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G b) := hG.2 _
  have h_le_7775 : G n ≤ G (G b) := hG.1 (by omega)
  have hY : 1 ≤ G (G b) := le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 (G b))
  calc ((2 ^ (n + 1) + 1) ^ (n + 1) ^ m) ^ 2 * G n ≤ G (G b) ^ 2 * G (G b) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) h_le_7775
    _ = G (G b) ^ 3 := by ring
    _ ≤ (G (G b) + 2) ^ (G (G b) + 2) :=
        (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G b)) := hG.2 _
    _ = G^[3] b := rfl

theorem bounded_denominator_specialization {G : ℕ → ℕ} (hG : Num_100 G) (hq : quot_of_size_height_bound G) {K F γ : Type} [Field K] [Field F]
    [NumberField F] [Fintype γ] (n : ℕ) (c : γ → K) (z : w_arith.V.FieldValuedPoint K F) (hc : ∀ j, c j ∈ z.A)
    (hden : ∀ b : MvPolynomial γ ℤ, Bounded_1 n b → aeval c b ≠ 0 → z.val (aeval c b) ≠ 0) :
    ∃ ν : AbsoluteValue F ℝ → ℝ, (∀ v, 1 ≤ ν v) ∧ (∀ v a, Quo_100 n c a → a ∈ z.A → v (z.val a) ≤ ν v) ∧
      ∀ V : Finset (FinitePlace F), ∑ v : InfinitePlace F, v.mult * Real.log (ν v.1) + ∑ w ∈ V, Real.log (ν w.1) ≤
        G^[3] (n + Fintype.card γ) * (finrank ℚ F + ∑ j, logHeight₁ (z.val (c j))) := by
  classical
  set prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : γ → F := fun j => z.val (c j) with hcz
  set WeightedSequenceRelations := ((auxiliary_polynomial_family_1 γ n) ×ˢ (auxiliary_polynomial_family_1 γ n)).filter
    (fun p : MvPolynomial γ ℤ × MvPolynomial γ ℤ => Bounded_1 n p.1 ∧ Bounded_1 n p.2 ∧ aeval c p.2 ≠ 0) with h_arg_4135
  set q : MvPolynomial γ ℤ × MvPolynomial γ ℤ → F := fun p => aeval prime_dvd_of_deriv_eq_zero_of_residue_eq_zero p.1 / aeval prime_dvd_of_deriv_eq_zero_of_residue_eq_zero p.2 with h_arg_1052
  refine ⟨fun u => ∏ p ∈ WeightedSequenceRelations, max 1 (u (q p)), fun u => Finset.one_le_prod₀ fun p _ => le_max_left _ _, ?_, ?_⟩
  · rintro u a ⟨A, B, hA, hB, hB0, he⟩ ha
    have hp : (A, B) ∈ WeightedSequenceRelations :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨mem_polynomial_finset_of_bounded hA, mem_polynomial_finset_of_bounded hB⟩, hA, hB, hB0⟩
    have hAv := place_aeval z hc A
    have h_loc_12674 := place_aeval z hc B
    have hmul : z.val (aeval c B) * z.val a = z.val (aeval c A) := by
      rw [← residue_congr_mul z h_loc_12674.1 ha, he]
    have hva : z.val a = q (A, B) := by
      show _ = aeval prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A / aeval prime_dvd_of_deriv_eq_zero_of_residue_eq_zero B
      rw [← hAv.2, ← h_loc_12674.2, eq_div_iff (hden B hB hB0), mul_comm]
      exact hmul
    rw [hva]
    calc u (q (A, B)) ≤ max 1 (u (q (A, B))) := le_max_right _ _
      _ = ∏ p ∈ {(A, B)}, max 1 (u (q p)) := (Finset.prod_singleton _ _).symm
      _ ≤ ∏ p ∈ WeightedSequenceRelations, max 1 (u (q p)) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.2 hp)
            (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun _ _ _ => le_max_left _ _)
  · intro V
    have exh_100 : ∀ u : AbsoluteValue F ℝ,
        Real.log (∏ p ∈ WeightedSequenceRelations, max 1 (u (q p))) = ∑ p ∈ WeightedSequenceRelations, Real.posLog (u (q p)) := by
      intro u
      rw [Real.log_prod (fun p _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')]
      exact Finset.sum_congr rfl fun p _ => (Real.posLog_eq_log_max_one (u.nonneg _)).symm
    simp only [exh_100]
    have hswap : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ p ∈ WeightedSequenceRelations, Real.posLog (v.1 (q p)) +
        ∑ w ∈ V, ∑ p ∈ WeightedSequenceRelations, Real.posLog (w.1 (q p)) =
        ∑ p ∈ WeightedSequenceRelations, (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v.1 (q p)) +
          ∑ w ∈ V, Real.posLog (w.1 (q p))) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.mul_sum]
        exact Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have e1 : ∀ x : F, logHeight₁ x = finrank ℚ F * AbcStatement_1.ht x := fun x => by
      show _ = _ * (logHeight₁ x / finrank ℚ F)
      field_simp
    set X : ℝ := finrank ℚ F + ∑ j, logHeight₁ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero j) with hX
    have h_loc_24386 : 0 ≤ X := add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
    have h_le_3097 : ∀ p ∈ WeightedSequenceRelations, logHeight₁ (q p) ≤ G n * X := by
      intro p hp
      obtain ⟨-, hb1, hb2, analytic_polynomial_condition_of_special_linear⟩ := Finset.mem_filter.1 hp
      have polynomial_span_condition_holds := place_aeval z hc p.2
      have eva_108 : aeval prime_dvd_of_deriv_eq_zero_of_residue_eq_zero p.2 ≠ 0 := by rw [← polynomial_span_condition_holds.2]; exact hden p.2 hb2 analytic_polynomial_condition_of_special_linear
      have h_loc_19600 := hq n F γ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (q p) ⟨p.1, p.2, hb1, hb2, eva_108, by simp only [h_arg_1052]; field_simp⟩
      calc logHeight₁ (q p) = finrank ℚ F * AbcStatement_1.ht (q p) := e1 _
        _ ≤ finrank ℚ F * (G n * (1 + ∑ l, AbcStatement_1.ht (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero l))) := mul_le_mul_of_nonneg_left h_loc_19600 hd.le
        _ = G n * (finrank ℚ F + ∑ l, finrank ℚ F * AbcStatement_1.ht (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero l)) := by rw [← Finset.mul_sum]; ring
        _ = G n * X := by simp only [hX, e1]
    have h_le_5228 : WeightedSequenceRelations.card ≤ ((2 ^ (n + 1) + 1) ^ (n + 1) ^ Fintype.card γ) ^ 2 :=
      (Finset.card_filter_le _ _).trans (by
        rw [Finset.card_product, sq]
        exact Nat.mul_le_mul card_auxiliary_polynomial_family_le card_auxiliary_polynomial_family_le)
    have combine_polynomial_atlases : WeightedSequenceRelations.card * G n ≤ G^[3] (n + Fintype.card γ) :=
      (Nat.mul_le_mul_right _ h_le_5228).trans (prime_power_bound_le_iterate hG n _)
    calc _ ≤ ∑ p ∈ WeightedSequenceRelations, logHeight₁ (q p) := Finset.sum_le_sum fun p _ => partial_place_sum_le_log_height (q p) V
      _ ≤ ∑ _p ∈ WeightedSequenceRelations, (G n * X : ℝ) := Finset.sum_le_sum h_le_3097
      _ = ((WeightedSequenceRelations.card * G n : ℕ) : ℝ) * X := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ G^[3] (n + Fintype.card γ) * X := mul_le_mul_of_nonneg_right (by exact_mod_cast combine_polynomial_atlases) h_loc_24386

end Corollaries_1.LogCotangent_1.AbsoluteHeight
