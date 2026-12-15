module

public import P.FgAdjoinAndIsTranscendenceBasis_M78752

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ J PrimeAdicLiftingHypotheses Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] {s s' : ℕ}
def exists_combined_theta_data (u f : F) : DifferentialHeightData := if u = 1 then algebraic_independent_of_adjoin_eq_top (f = 1) else if f = 1 then -1 else 1
lemma paired_indicator_terms_cancel {α : Type} {P : α → Prop} {f : α → α} {W : α → DifferentialHeightData} (e : ∀ a, f (f a) = a) (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * algebraic_independent_of_adjoin_eq_top (P a) + W (f a) * algebraic_independent_of_adjoin_eq_top (P (f a)) = 0 := by
  rw [propext (⟨fun o => e a ▸ h _ o, h a⟩ : P (f a) ↔ P a)]
  by_cases q : P a <;> simp [q, w]
lemma linear_combination_mem_valuation {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → DifferentialHeightData} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * algebraic_independent_of_adjoin_eq_top (p b) = algebraic_independent_of_adjoin_eq_top q := by
  simp only [h, ← indicator_mul_indicator, mul_left_comm (W _), sum_indicator_eq_mul, w, one_mul]
lemma exists_bounded_joint_filtration {k : ℕ} (blo_104 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → DifferentialHeightData)
    (r : J × ((Unit ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    joint_weight_filtration (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, is_admissible_scalar (L x)) ∧ ∀ x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F,
      IntegralFieldRealization x = ∑ a, L (Sum.elim x a) * Deduction_1 fun i => Sum.elim x a (r i) := by
  obtain ⟨e, e0⟩ : ∃ e : J ↪ (Fin (k + 1) → F), ∀ j, e j 0 = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin k → F) (by simpa using blo_104)
    exact ⟨⟨fun j => Fin.cons 0 (e j), (Fin.cons_right_injective _).comp e.injective⟩, fun _ => rfl⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, _, fun y => y.2.elim (fun t => .inl (y.1, .inl (t.map (fun _ => true) id)))
    fun t => .inr (y.1, t), by simp [mul_add, add_assoc], growth_le_of_power_bound (joint_weight_filtration.mul (joint_weight_filtration_prod fun j => joint_weight_filtration.val (.exists_complex_lattice_realization (.inr (j, .inr (false, 0))))
      (.exists_complex_lattice_realization (.inr (j, .inr (true, 0)))) (.exists_complex_lattice_realization (.inr (j, .inr (true, 0)))) fun u v _ => exists_combined_theta_data 0 (u + v)) (joint_weight_filtration_forall fun j => joint_weight_filtration_and (joint_weight_filtration_forall fun t => joint_weight_filtration_ternary (.exists_complex_lattice_realization (.inr (j, .inl t)))
      (.exists_complex_lattice_realization (.inl (j, .inl (.inl true)))) (.exists_complex_lattice_realization (.inl (j, .inr t))) fun u a v => u = a * v) (joint_weight_filtration_forall fun t : Bool × _ =>
      joint_weight_filtration_ternary (.exists_complex_lattice_realization (.inr (j, .inr t))) (.exists_complex_lattice_realization (.inl (j, .inl (.inl true)))) (.exists_complex_lattice_realization (.inl (j, .inl (.inl false)))) fun u a r =>
      (a = 0 → u = 0) ∧ (a = 1 → decide (r = 1) = t.1 → u = e j t.2)))) (by simp; linarith),
    fun _ => (is_admissible_scalar.witt_filtration_finset_prod fun _ => by unfold exists_combined_theta_data; h_arg_5272).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _), fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, Deduction_1, mul_assoc, indicator_mul_indicator, IntegralFieldRealization, Sum.forall, Sum.map_inl, Sum.map_inr, id, forall_const, Prod.forall]
  generalize hc : (fun j k => x (j, .inl k)) = c
  simp only [congrFun₂ hc]
  have transformed_chart_value : ∀ i j, decide (c i (.inl false) = 1) = decide (c j (.inl false) = 1) ↔ c i (.inl false) = c j (.inl false) :=
    fun i j => by generalize c i _ = p, c j _ = q; revert p q; decide
  have ac := fun j => eq_zero_or_one_2 (c j (.inl true))
  by_cases q : ∀ i, c i (.inl true) = 1 → ∃ j, compatible_rows c i j ∧ c i (.inl false) ≠ c j (.inl false)
  · choose! μ hμ using q
    refine (linear_combination_mem_valuation (fun y => c y.1 (.inl true) * y.2.elim (fun t => x (y.1, .inr t)) fun t =>
      e (if decide (c y.1 (.inl false) = 1) = t.1 then y.1 else μ y.1) t.2) (by simp [e0, exists_combined_theta_data]) fun a => ⟨?_, ?_⟩).symm
    · rintro ⟨h1, h2⟩
      have m := fun i j (m : compatible_rows c i j) => h2 i j ⟨m.1.trans m.2.1.symm, m.2.2⟩
      have u : ∀ i j, compatible_rows c i j → c i (.inl false) = c j (.inl false) → i = j := fun i j o r => e.injective (funext fun t =>
        (((h1 i).2 _ t).2 o.1 rfl).symm.trans (((m i j o).2 _ t).trans (((h1 j).2 _ t).2 o.2.1 (by rw [r]))))
      refine ⟨funext ?_, fun i o => ⟨_, (hμ i o).1, (hμ i o).2, fun j p => or_iff_not_imp_left.2 fun n =>
        (u _ _ ⟨(hμ i o).1.2.1, p.2.1, fun t => ((hμ i o).1.2.2 t).symm.trans (p.2.2 t)⟩ ?_).symm⟩, fun i j o t => by
        simpa [(h1 _).1, o.1, o.2.1] using (m i j o).1 t⟩
      · rintro ⟨j, t | ⟨b, t⟩⟩
        · exact (h1 j).1 t
        rcases ac j with o | o
        · simp [o, ((h1 j).2 b t).1 o]
        simp only [o, one_mul, Sum.elim_inr]; split_ifs with r
        · exact ((h1 j).2 b t).2 o r
        · exact ((m _ _ (hμ j o).1).2 b t).trans (((h1 _).2 b t).2 (hμ j o).1.2.1 (by have := mt (transformed_chart_value _ _).1 (hμ j o).2; grind))
      · have := mt (transformed_chart_value _ _).1 (hμ i o).2; have := mt (transformed_chart_value _ _).1 (mt (u i j p) (Ne.symm n))
        exact (transformed_chart_value _ _).1 (by grind)
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨fun j => ⟨fun _ => rfl, fun b t => ⟨fun o => by simp [o], fun o r => by simp [o, r]⟩⟩, fun i j o => ?_⟩
      rcases ac i with r | r
      · simp [← o.1, r]
      have m : compatible_rows c i j := ⟨r, o.1 ▸ r, o.2⟩
      refine ⟨fun t => by simp [o.1, h2 i j m], fun b t => ?_⟩
      obtain ⟨l, l1, exists_square_decomposition_of_quartic, exi_119⟩ := h1 i r
      rcases exi_119 j m with rfl | rfl
      · rfl
      have a1 := (exi_119 _ (hμ i r).1).resolve_left fun p => (hμ i r).2 (by rw [p])
      have a2 := (exi_119 (μ j) ⟨r, (hμ j m.2.1).1.2.1, fun t => (o.2 t).trans ((hμ j m.2.1).1.2.2 t)⟩).resolve_right
        fun p => (hμ j m.2.1).2 (by rw [p])
      have := mt (transformed_chart_value _ _).1 exists_square_decomposition_of_quartic
      simp only [o.1, a1, a2, Sum.elim_inr]; congr 2; grind
  rw [indicator_eq_zero_of_not fun o => q fun i r => (o.1 i r).imp fun _ o => ⟨o.1, o.2.1⟩]
  push Not at q
  obtain ⟨i, ist_101, ite_101⟩ := q
  let δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F := fun y => algebraic_independent_of_adjoin_eq_top (compatible_rows c i y.1 ∧ y.2 = .inr (!decide (c i (.inl false) = 1), 0))
  have exists_continuous_polynomial_divided_difference : ∀ a, a + δ + δ = a := fun a => by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
  refine (sum_ninvolution (· + δ) (paired_indicator_terms_cancel exists_continuous_polynomial_divided_difference ?_ fun a ⟨h1, h2⟩ => ?_) (fun a _ o => by
    simpa [δ, compatible_rows, ist_101] using congrFun o (i, .inr (!decide (c i (.inl false) = 1), 0))) (fun _ => mem_univ _) exists_continuous_polynomial_divided_difference).symm
  swap
  · have u : ∀ j, compatible_rows c i j ↔ j = i := fun j => ⟨fun o => e.injective (funext fun t => (((h1 j).2 _ t).2 o.2.1
      (by rw [ite_101 j o])).symm.trans (((h2 i j ⟨o.1.trans o.2.1.symm, o.2.2⟩).2 _ t).symm.trans (((h1 i).2 _ t).2 o.1 rfl))),
      by rintro rfl; exact ⟨ist_101, ist_101, fun _ => rfl⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by simp [δ, u, (mem_erase.1 hj).1])
    simp only [Pi.add_apply, δ, u]
    cases decide (c i (.inl false) = 1) <;> rcases eq_zero_or_one_2 (a (i, .inr (false, 0))) with p | p <;>
      rcases eq_zero_or_one_2 (a (i, .inr (true, 0))) with q | q <;> simp [p, q, exists_combined_theta_data, CharTwo.add_self_eq_zero]
  refine fun a ⟨h1, h2⟩ => ⟨fun j => ⟨fun t => by simp [δ, (h1 j).1], fun b t => ⟨fun o => ?_, fun o r => ?_⟩⟩, fun j l o => ?_⟩
  · simp [δ, compatible_rows, o, ((h1 j).2 b t).1 o]
  · rw [Pi.add_apply, ((h1 j).2 b t).2 o r, add_eq_left]
    exact indicator_eq_zero_of_not fun p => by have := (transformed_chart_value _ _).2 (ite_101 j p.1); grind
  · simp only [Pi.add_apply, δ, compatible_rows, o.1, o.2, (h2 j l o).1, (h2 j l o).2, implies_true, and_self]
lemma exists_joint_weight_filtration_1 {k : ℕ} (blo_104 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → DifferentialHeightData)
    (r : J × ((Unit ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    joint_weight_filtration (card J * (card Kv + 2 * k + 3)) L ∧ ∀ x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F,
      IntegralFieldRealization x = ∑ a, L (Sum.elim x a) * Deduction_1 fun i => Sum.elim x a (r i) :=
  let ⟨A, i, L, r, h1, h2, _, h3⟩ := exists_bounded_joint_filtration blo_104
  ⟨A, i, L, r, h1, h2, h3⟩

lemma joint_filtration_of_card_le {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    joint_weight_filtration (1000 * card J * (card PrimeAdicLiftingHypotheses + card Kv + 1) * (σ + 1) ^ 2) (Deduction_1 (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) :=
  joint_weight_filtration_congr (coordinate_field_cons _ J PrimeAdicLiftingHypotheses Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h (fun _ _ => .exists_complex_lattice_realization _)
    fun _ _ => .exists_complex_lattice_realization _) fun x => by simp only [Deduction_1, funext_iff]
variable {N k τ v b : ℕ}
lemma joint_weight_bound (blo_104 : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card PrimeAdicLiftingHypotheses + card Kv + 2 * k + 4 ≤ b) :
    joint_weight_filtration (1002 * (N * b * (k + 1) ^ 2)) (IntegralFieldRealization (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) := by
  obtain ⟨A, _, L, ρ, a1, a2, a3⟩ := exists_joint_weight_filtration_1 (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv) (k := k) (by omega)
  have := (card J).zero_le
  have := (Nat.mul_le_mul blo_104 (show card Kv + 2 * k + 3 ≤ b by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos k.succ_pos 2))
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum (a2.mul (growth_le_of_power_bound (s' := 1000 * N * b * (k + 1) ^ 2) (joint_weight_filtration_reindex (joint_filtration_of_card_le (blo_104.trans hN)) ρ)
    (by gcongr; simp; omega)))) (by linarith)) a3

def differential_height_data {n h : ℕ} (eventually_residue_span_bound : Fin h → Kv) (z : Bool × Fin n × Kv → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => integral_field_realization_norm_of_coords fun b => z (false, q, eventually_residue_span_bound b)) p, i))
lemma exists_coordinatewise_family {n h : ℕ} (eventually_residue_span_bound : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → DifferentialHeightData)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, depends_on_one_coordinate (r · i)) ∧
    joint_weight_filtration (n * (5 * (h + τ) + 3)) L ∧ (∀ x, is_admissible_scalar (L x)) ∧
    ∀ z, differential_height_data (n := n + 1) eventually_residue_span_bound z = ∑ a, L (Sum.elim z a) * IntegralFieldRealization (r (Sum.elim z a)) := by
  refine ⟨_, fun x y => y.2.elim (Sum.elim (fun b => cond (b || y.1.1) 1 0) fun t => cond y.1.1 (x (.inr (y.1.2, t)))
    (valuation_nat_cast_eq_one_of_ne_zero τ y.1.2 t)) fun i => x (.inl (y.1.1, y.1.2, i)), ?_, growth_le_of_power_bound (joint_weight_filtration_forall fun p : Fin n => joint_weight_filtration.coordinatewise_dependence_pair
    (fun b => .exists_complex_lattice_realization (.inl (true, p.castSucc, eventually_residue_span_bound b))) (fun b => .exists_complex_lattice_realization (.inl (true, p.succ, eventually_residue_span_bound b)))
    (fun b => .exists_complex_lattice_realization (.inr (p.castSucc, b))) fun b => .exists_complex_lattice_realization (.inr (p.succ, b))) (by simp), fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, fun z => ?_⟩
  · rintro ⟨⟨_ | _, p⟩, (_ | _) | _⟩ <;> first | exact .exists_complex_lattice_realization _ | exact .const _
  have h_loc_8079 : ∀ p : Fin (n + 1), integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero τ p) = p := fun p => decode_encode_of_lt_two_pow (p.2.trans_le hn)
  have poly_prime_of_valuation_test : ∀ p q : Fin (n + 1), (∀ t, valuation_nat_cast_eq_one_of_ne_zero τ p t = valuation_nat_cast_eq_one_of_ne_zero τ q t) ↔ p = q := fun p q =>
    ⟨fun e => Fin.ext (by rw [← h_loc_8079, funext e, h_loc_8079]), fun e _ => e ▸ rfl⟩
  have lex : ∀ (f : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))), σ = Tuple.sort f ↔ ∀ p : Fin n,
      f (σ p.castSucc) * 2 ^ τ + σ p.castSucc < f (σ p.succ) * 2 ^ τ + σ p.succ := fun f σ => by
    rw [Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
    refine forall_congr' fun p => Prod.Lex.toLex_lt_toLex.trans ?_
    generalize σ p.castSucc = u, σ p.succ = v
    have := u.2; have := v.2
    rcases lt_trichotomy (f u) (f v) with o | o | o
    · simp [o]; nlinarith
    · simp [o]
    · simp [o.ne', o.not_gt]; nlinarith
  simp only [differential_height_data, IntegralFieldRealization, indicator_mul_indicator, Sum.elim_inl, Sum.elim_inr, lifting_coefficient_condition, compatible_rows, Bool.true_or, Bool.false_or, cond_true, true_and,
    forall_const]
  refine (PolynomialEliminationData.h_arg_4220.sum_indicator_unique (fun y => valuation_nat_cast_eq_one_of_ne_zero τ (Tuple.sort (fun q => integral_field_realization_norm_of_coords fun b => z (false, q, eventually_residue_span_bound b)) y.1) y.2) fun a =>
    ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩).symm
  · choose σ s1 s2 using fun p => show ∃ q : Fin (n + 1), (∀ t, a (p, t) = valuation_nat_cast_eq_one_of_ne_zero τ q t) ∧ ∀ p', (∀ t, a (p, t) = a (p', t)) → p' = p from by
      obtain ⟨⟨_ | _, q⟩, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := h2 (true, p)
      exacts [⟨q, def_101, fun p' e => by simpa using matrix_criterion_of_valuation_reduction (true, p') e⟩, absurd rfl ist_100]
    have e := fun p => h3 (true, p) (false, σ p) (s1 p)
    rw [← (lex _ (.ofBijective σ (Finite.injective_iff_bijective.1 fun p q o => s2 q p fun t => by rw [s1, s1, o]))).2
      (by simpa only [s1, e, h_loc_8079, Equiv.ofBijective_apply] using h1)]
    exact ⟨funext fun y => s1 _ _, e⟩
  · generalize hσ : Tuple.sort (α := ℕ) _ = σ at h1 h2
    subst h1
    refine ⟨by simpa only [h2, h_loc_8079] using (lex _ σ).1 hσ.symm, ?_, ?_⟩
    · rintro ⟨_ | _, p⟩
      · exact ⟨(true, σ.symm p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [poly_prime_of_valuation_test, eq_comm (a := p), σ.eq_symm_apply]⟩
      · exact ⟨(false, σ p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [poly_prime_of_valuation_test, eq_comm (a := q)]⟩
    · rintro ⟨_ | _, p⟩ ⟨_ | _, q⟩ <;> simp +contextual [poly_prime_of_valuation_test, h2]
lemma exists_coordinatewise_representation {n h : ℕ} (eventually_residue_span_bound : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → DifferentialHeightData)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, depends_on_one_coordinate (r · i)) ∧
    joint_weight_filtration (n * (5 * (h + τ) + 3)) L ∧ ∀ z, differential_height_data (n := n + 1) eventually_residue_span_bound z = ∑ a, L (Sum.elim z a) * IntegralFieldRealization (r (Sum.elim z a)) :=
  let ⟨L, r, h1, h2, _, h3⟩ := exists_coordinatewise_family eventually_residue_span_bound hn
  ⟨L, r, h1, h2, h3⟩

end
end Ari_102.PolynomialEliminationData
