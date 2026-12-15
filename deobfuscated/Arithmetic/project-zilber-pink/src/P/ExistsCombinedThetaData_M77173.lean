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
variable {ι κ J PrimeAdicLiftingHypotheses Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]
  {s s' : ℕ}
def exists_combined_theta_data (u f : F) : DifferentialHeightData := if u = 1 then algebraic_independent_of_adjoin_eq_top (f = 1) else if f = 1 then -1 else 1
private lemma equiv_comp_symm_coordinates (u f : F) : is_admissible_scalar (exists_combined_theta_data u f) := by unfold exists_combined_theta_data; h_arg_5272
private lemma theta_data_zero_zero : exists_combined_theta_data 0 0 = 1 := by
  unfold exists_combined_theta_data; rw [if_neg (by decide), if_neg (by decide)]
private lemma theta_character_add (a : F) : exists_combined_theta_data 0 (a + 1) = -exists_combined_theta_data 0 a := by
  have z : (0 : F) ≠ 1 := by decide
  have o : (1 : F) + 1 = 0 := by decide
  rcases eq_zero_or_one_2 a with rfl | rfl <;> simp [exists_combined_theta_data, z, o]
lemma paired_indicator_terms_cancel {α : Type} {P : α → Prop} {f : α → α} {W : α → DifferentialHeightData} (e : ∀ a, f (f a) = a)
    (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * algebraic_independent_of_adjoin_eq_top (P a) + W (f a) * algebraic_independent_of_adjoin_eq_top (P (f a)) = 0 := by
  by_cases p : P a
  · rw [indicator_eq_one_of_true p, indicator_eq_one_of_true (h a p), w a p]; ring
  · rw [indicator_eq_zero_of_not p, indicator_eq_zero_of_not fun q => p (e a ▸ h _ q)]; ring
lemma linear_combination_mem_valuation {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → DifferentialHeightData} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * algebraic_independent_of_adjoin_eq_top (p b) = algebraic_independent_of_adjoin_eq_top q := by
  rw [Fintype.sum_eq_single a fun b hb => by simp [h, hb]]; simp [h, w]
lemma exists_bounded_joint_filtration {k : ℕ} (blo_104 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → DifferentialHeightData)
    (r : J × ((Unit ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A),
    card A ≤ card J * (card Kv + 2 * k + 2) ∧
    joint_weight_filtration (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, is_admissible_scalar (L x)) ∧ ∀ x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F,
      IntegralFieldRealization x = ∑ a, L (Sum.elim x a) * Deduction_1 fun i => Sum.elim x a (r i) := by
  have h_le_1258 : ∀ j, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero k (Fintype.equivFin J j)) = Fintype.equivFin J j :=
    fun j => decode_encode_of_lt_two_pow ((Fin.is_lt _).trans_le blo_104)
  obtain ⟨e, he, he0⟩ : ∃ e : J → Fin (k + 1) → F, Function.Injective e ∧ ∀ j, e j 0 = 0 :=
    ⟨fun j => Fin.cons 0 (valuation_nat_cast_eq_one_of_ne_zero k (Fintype.equivFin J j)), fun i j h =>
      (Fintype.equivFin J).injective <|
      Fin.ext <| by simpa only [Fin.tail_cons, h_le_1258] using congrArg (fun g => integral_field_realization_norm_of_coords (Fin.tail g)) h,
      fun _ => Fin.cons_zero _ _⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, fun y =>
    (∏ j, exists_combined_theta_data 0 (y (.inr (j, .inr (true, 0))) + y (.inr (j, .inr (false, 0))))) *
    algebraic_independent_of_adjoin_eq_top (∀ j, (∀ v, y (.inr (j, .inl v)) = y (.inl (j, .inl (.inl true))) * y (.inl (j, .inr v))) ∧
      ∀ evaluate_at : Bool × Fin (k + 1), (y (.inl (j, .inl (.inl true))) = 1 →
        (y (.inl (j, .inl (.inl false))) = 1 ↔ evaluate_at.1 = true) → y (.inr (j, .inr evaluate_at)) = e j evaluate_at.2) ∧
        (y (.inl (j, .inl (.inl true))) ≠ 1 → y (.inr (j, .inr evaluate_at)) = 0)),
    fun w => w.2.elim (fun u => .inl (w.1, .inl (u.map (fun _ => true) id))) fun c => .inr (w.1, c),
    le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; ring),
    ?_, fun y => (is_admissible_scalar.witt_filtration_finset_prod fun _ => equiv_comp_symm_coordinates _ _).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _), fun x => ?_⟩
  · refine (joint_weight_filtration.mul (joint_weight_filtration_prod fun j => joint_weight_filtration.val (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (j, .inr (true, 0))))
      (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (j, .inr (false, 0)))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (j, .inr (false, 0))))
      (fun u v _ => exists_combined_theta_data 0 (u + v)) fun _ _ _ => equiv_comp_symm_coordinates _ _) (joint_weight_filtration_forall fun j => joint_weight_filtration_and
      (joint_weight_filtration_forall fun v => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (j, .inl v))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (j, .inl (.inl true))))
        (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (j, .inr v))) fun m a b => m = a * b)
      (joint_weight_filtration_forall fun evaluate_at => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (j, .inl (.inl true))))
        (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (j, .inl (.inl false)))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (j, .inr evaluate_at)))
        fun a ρ m => (a = 1 → (ρ = 1 ↔ evaluate_at.1 = true) → m = e j evaluate_at.2) ∧ (a ≠ 1 → m = 0)))).mono
      (le_of_eq (by simp; ring)) fun _ => rfl
  let a := fun j => x (j, .inl (.inl true))
  let o := fun j => x (j, .inl (.inl false))
  let M := compatible_rows fun j k => x (j, .inl k)
  let W : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → DifferentialHeightData := fun b =>
    ∏ j, exists_combined_theta_data 0 (b (j, .inr (true, 0)) + b (j, .inr (false, 0)))
  let P : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → Prop := fun b =>
    (∀ j, (∀ v, b (j, .inl v) = a j * x (j, .inr v)) ∧
      ∀ evaluate_at : Bool × Fin (k + 1), (a j = 1 →
        (o j = 1 ↔ evaluate_at.1) → b (j, .inr evaluate_at) = e j evaluate_at.2) ∧
        (a j ≠ 1 → b (j, .inr evaluate_at) = 0)) ∧
    ∀ i j, (∀ u : Unit ⊕ PrimeAdicLiftingHypotheses, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) → ∀ w, b (i, w) = b (j, w)
  refine Eq.trans ?_ (Fintype.sum_congr (fun a => W a * algebraic_independent_of_adjoin_eq_top (P a)) _ fun a =>
    ((congrArg (HMul.hMul (W a)) (indicator_mul_indicator _ _)).symm.trans (mul_assoc _ _ _).symm))
  have hU : ∀ i j, (∀ u : Unit ⊕ PrimeAdicLiftingHypotheses, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) ↔ a i = a j ∧
      ∀ t, x (i, .inl (.inr t)) = x (j, .inl (.inr t)) := fun i j => by simp [Sum.forall, a]
  have fl : ∀ (a c : F) (β : Bool), a ≠ c → ((c = 1 ↔ β) ↔ ¬(a = 1 ↔ β)) := by decide
  have two : ∀ a b c : F, a ≠ b → a ≠ c → b = c := by decide
  have mtr : ∀ i j l, M i j → M i l →
      M j l :=
    fun i j l m m' => ⟨m.2.1, m'.2.1, fun t => (m.2.2 t).symm.trans (m'.2.2 t)⟩
  have com_124 : ∀ b, P b → ∀ i j, M i j → ∀ w, b (i, w) = b (j, w) :=
    fun b hb i j m => hb.2 i j ((hU i j).2 ⟨m.1.trans m.2.1.symm, m.2.2⟩)
  have own : ∀ b, P b → ∀ j, a j = 1 → ∀ (β : Bool) t,
      (o j = 1 ↔ β) → b (j, .inr (β, t)) = e j t :=
    fun b hb j h β t hβ => ((hb.1 j).2 (β, t)).1 h hβ
  have sta_101 : ∀ b, P b → ∀ i j, M i j →
      o i = o j → i = j :=
    fun b hb i j m hr => he (funext fun t => by
      rw [← own b hb i m.1 (decide (o i = 1)) t (by simp), com_124 b hb i j m,
        own b hb j m.2.1 (decide (o i = 1)) t (by simp [hr])])
  rw [IntegralFieldRealization]
  by_cases H : ∀ i, a i = 1 → ∃ μ, M i μ ∧
      o i ≠ o μ
  · choose! μ hμ using H
    obtain ⟨a0, hm, hn⟩ : ∃ a0 : J × (Kv ⊕ Bool × Fin (k + 1)) → F,
        (∀ j v, a0 (j, .inl v) = a j * x (j, .inr v)) ∧ ∀ j β t,
        a0 (j, .inr (β, t)) = if a j = 1 then
          (if (o j = 1 ↔ β) then e j t else e (μ j) t) else 0 :=
      ⟨fun w => w.2.elim (fun v => a w.1 * x (w.1, .inr v)) fun evaluate_at =>
        if a w.1 = 1 then (if (o w.1 = 1 ↔ evaluate_at.1)
          then e w.1 evaluate_at.2 else e (μ w.1) evaluate_at.2) else 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
    symm
    refine linear_combination_mem_valuation a0 ?_ fun b => ?_
    · exact prod_eq_one fun j _ => by rw [hn, hn]; split_ifs <;> simp [he0, theta_data_zero_zero]
    constructor
    · intro hb
      have other : ∀ i j, M i j →
          o i ≠ o j → j = μ i :=
        fun i j m hr => sta_101 b hb j (μ i) (mtr i j (μ i) m (hμ i m.1).1) (two _ _ _ hr (hμ i m.1).2)
      refine ⟨funext fun ⟨j, w⟩ => ?_, fun i h => ⟨μ i, (hμ i h).1, (hμ i h).2, fun l m => ?_⟩,
        fun i j m v => ?_⟩
      · rcases w with v | ⟨β, t⟩
        · rw [hm]; exact (hb.1 j).1 v
        · rw [hn]; split_ifs with h1 h2
          · exact own b hb j h1 β t h2
          · rw [com_124 b hb j (μ j) (hμ j h1).1]
            exact own b hb _ (hμ j h1).1.2.1 β t ((fl _ _ β (hμ j h1).2).2 h2)
          · exact ((hb.1 j).2 (β, t)).2 h1
      · by_cases hr : o i = o l
        · exact .inl (sta_101 b hb i l m hr).symm
        · exact .inr (other i l m hr)
      · have := com_124 b hb i j m (.inl v)
        have m1 : a i = 1 := m.1
        have dot_product_singleton_words : a j = 1 := m.2.1
        rw [(hb.1 i).1, (hb.1 j).1, m1, dot_product_singleton_words, one_mul, one_mul] at this; exact this
    · rintro ⟨rfl, wed_100, com_102⟩
      have uniq : ∀ i l, M i l → l = i ∨ l = μ i := fun i l m => by
        obtain ⟨j, -, -, general_position_polynomial_transform⟩ := wed_100 i m.1
        rcases general_position_polynomial_transform (μ i) (hμ i m.1).1 with h | h
        · exact absurd (congrArg o h.symm) (hμ i m.1).2
        · rw [h]; exact general_position_polynomial_transform l m
      refine ⟨fun j => ⟨hm j, fun ⟨β, t⟩ => ⟨fun h1 h2 => by rw [hn, if_pos h1, if_pos h2],
        fun h1 => by rw [hn, if_neg h1]⟩⟩, fun i j hij => ?_⟩
      obtain ⟨ha, polynomial_growth_of_matrix_bounds⟩ := (hU i j).1 hij
      rintro (v | ⟨β, t⟩)
      · rw [hm, hm, ha]
        rcases eq_zero_or_one_2 (a j) with h | h
        · rw [h, zero_mul, zero_mul]
        · rw [com_102 i j ⟨ha.trans h, h, polynomial_growth_of_matrix_bounds⟩ v]
      · rw [hn, hn, ha]
        by_cases h : a j = 1
        · rw [if_pos h, if_pos h]
          have m : M i j := ⟨ha.trans h, h, polynomial_growth_of_matrix_bounds⟩
          rcases uniq i j m with rfl | hj
          · rfl
          rcases uniq j i (mtr i j i m ⟨m.1, m.1, fun _ => rfl⟩) with rfl | hi
          · rfl
          have hr : o i ≠ o j := by
            rw [hj]; exact (hμ i m.1).2
          rw [← hj, ← hi]
          by_cases hA : (o i = 1 ↔ β)
          · rw [if_pos hA, if_neg fun hB => (fl _ _ β hr).1 hB hA]
          · rw [if_neg hA, if_pos ((fl _ _ β hr).2 hA)]
        · rw [if_neg h, if_neg h]
  · push_neg at H
    obtain ⟨i, hi, hno⟩ := H
    have h_loc_20330 : M i i := ⟨hi, hi, fun _ => rfl⟩
    refine (indicator_eq_zero_of_not ?_).trans ?_
    · rintro ⟨wed_100, -⟩; obtain ⟨j, m, r, -⟩ := wed_100 i hi; exact r (hno j m)
    obtain ⟨δ, h_loc_18390, h_le_1979⟩ : ∃ δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F, (∀ j v, δ (j, .inl v) = 0) ∧
        ∀ j β t, δ (j, .inr (β, t)) = if M i j ∧
          ¬(o i = 1 ↔ β) ∧ t = 0 then 1 else 0 :=
      ⟨fun w => w.2.elim (fun _ => 0) fun evaluate_at => if M i w.1 ∧
        ¬(o i = 1 ↔ evaluate_at.1) ∧ evaluate_at.2 = 0 then 1 else 0,
        fun _ _ => rfl, fun _ _ _ => rfl⟩
    have cls : ∀ b, P b → ∀ j, M i j → j = i :=
      fun b hb j m => (sta_101 b hb i j m (hno j m)).symm
    have hP : ∀ b, P b → P (b + δ) := fun b hb =>
      ⟨fun j => ⟨fun v => by rw [Pi.add_apply, h_loc_18390, add_zero]; exact (hb.1 j).1 v,
        fun ⟨β, t⟩ => ⟨fun h1 h2 => by
          rw [Pi.add_apply, h_le_1979, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).1 h1 h2
          · exact fun c => c.2.1 (by rwa [hno j c.1]),
        fun h1 => by
          rw [Pi.add_apply, h_le_1979, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).2 h1
          · exact fun c => h1 c.1.2.1⟩⟩,
      fun i' j' hij w => by
        obtain ⟨ha, polynomial_growth_of_matrix_bounds⟩ := (hU i' j').1 hij
        have hm : M i i' ↔ M i j' :=
          ⟨fun m => ⟨m.1, ha.symm.trans m.2.1, fun t => (m.2.2 t).trans (polynomial_growth_of_matrix_bounds t)⟩,
           fun m => ⟨m.1, ha.trans m.2.1, fun t => (m.2.2 t).trans (polynomial_growth_of_matrix_bounds t).symm⟩⟩
        rcases w with v | ⟨β, t⟩
        · rw [Pi.add_apply, Pi.add_apply, h_loc_18390, h_loc_18390, hb.2 i' j' hij]
        · rw [Pi.add_apply, Pi.add_apply, h_le_1979, h_le_1979, hb.2 i' j' hij, hm]⟩
    have hW : ∀ b, P b → W (b + δ) = -W b := fun b hb => by
      have hd : ∀ j, j ≠ i → ∀ β, δ (j, .inr (β, 0)) = 0 := fun j hj β => by
        rw [h_le_1979, if_neg]; exact fun c => hj (cls b hb j c.1)
      have hdi : δ (i, .inr (true, 0)) + δ (i, .inr (false, 0)) = 1 := by
        have z : (0 : F) ≠ 1 := by decide
        rw [h_le_1979, h_le_1979]; rcases eq_zero_or_one_2 (o i) with h | h <;> simp [h, h_loc_20330, z]
      show ∏ j, _ = -∏ j, _
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), ← neg_mul]
      congr 1
      · rw [Pi.add_apply, Pi.add_apply, add_add_add_comm, hdi, theta_character_add]
      · exact prod_congr rfl fun j hj => by
          rw [Pi.add_apply, Pi.add_apply, hd j (ne_of_mem_erase hj), hd j (ne_of_mem_erase hj),
            add_zero, add_zero]
    have exists_continuous_polynomial_divided_difference : ∀ a : F, a + a = 0 := by decide
    have hgg : ∀ b : J × (Kv ⊕ Bool × Fin (k + 1)) → F, b + δ + δ = b := fun b => funext fun w => by
      rw [Pi.add_apply, Pi.add_apply, add_assoc, exists_continuous_polynomial_divided_difference, add_zero]
    symm
    refine sum_ninvolution (fun b => b + δ) (fun b => paired_indicator_terms_cancel (f := fun b => b + δ) hgg hP hW b)
      (fun b _ h => ?_) (fun _ => mem_univ _) hgg
    have := congrFun h (i, .inr (decide (o i ≠ 1), 0))
    rw [Pi.add_apply, h_le_1979, if_pos] at this
    · simp at this
    · exact ⟨h_loc_20330, by simp, rfl⟩
lemma joint_filtration_of_card_le {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    joint_weight_filtration (1000 * card J * (card PrimeAdicLiftingHypotheses + card Kv + 1) * (σ + 1) ^ 2)
      (Deduction_1 (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) :=
  joint_weight_filtration_congr (coordinate_field_cons _ J PrimeAdicLiftingHypotheses Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h
    (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun x => by simp only [Deduction_1, funext_iff]
variable {N k τ v b : ℕ}
lemma joint_weight_bound (blo_104 : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card PrimeAdicLiftingHypotheses + card Kv + 2 * k + 4 ≤ b) :
    joint_weight_filtration (1002 * (N * b * (k + 1) ^ 2)) (IntegralFieldRealization (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) := by
  obtain ⟨A, _, L, r, hA, hL, -, e⟩ := exists_bounded_joint_filtration (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv) (blo_104.trans hN)
  refine growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_sum (hL.mul (joint_weight_filtration_reindex (joint_filtration_of_card_le (PrimeAdicLiftingHypotheses := Unit ⊕ PrimeAdicLiftingHypotheses)
    (Kv := Kv ⊕ Bool × Fin (k + 1)) (blo_104.trans hN)) r))) e) ?_
  have h1 := Nat.mul_le_mul_right ((k + 1) ^ 2) (Nat.mul_le_mul blo_104 hb)
  have h2 : N * b ≤ N * b * (k + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at *
  nlinarith

def differential_height_data {n h : ℕ} (eventually_residue_span_bound : Fin h → Kv) (z : Bool × Fin n × Kv → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => integral_field_realization_norm_of_coords fun b => z (false, q, eventually_residue_span_bound b)) p, i))
private lemma wedge_derivative_comparison {a b x y M : ℕ} (hx : x < M) (hy : y < M) :
    a * M + x < b * M + y ↔ a < b ∨ a = b ∧ x < y := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := Nat.mul_le_mul_right M (show a + 1 ≤ b from h)
    simp only [h, true_or, iff_true]; nlinarith
  · simp
  · have := Nat.mul_le_mul_right M (show b + 1 ≤ a from h)
    simp only [h.not_gt, h.ne', false_or, false_and, iff_false, not_lt]; nlinarith
private lemma lifting_sum_coefficients {N : ℕ} {V : Type} (hN : N ≤ 2 ^ τ) (T : Bool × Fin N → Fin τ → F)
    (hT : ∀ q, T (false, q) = valuation_nat_cast_eq_one_of_ne_zero τ q) (v : Bool × Fin N → V → F) :
    (lifting_coefficient_condition (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) ∧
      ∀ i j, compatible_rows (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) i j →
        ∀ k, v i k = v j k) ↔
    ∃ σ : Fin N ≃ Fin N, ∀ p, T (true, p) = valuation_nat_cast_eq_one_of_ne_zero τ (σ p) ∧ v (true, p) = v (false, σ p) := by
  have wed_100 : ∀ q q' : Fin N, valuation_nat_cast_eq_one_of_ne_zero τ q = valuation_nat_cast_eq_one_of_ne_zero τ q' ↔ q = q' := fun q q' =>
    ⟨fun e => Fin.ext (by rw [← decode_encode_of_lt_two_pow (q.2.trans_le hN), e, decode_encode_of_lt_two_pow (q'.2.trans_le hN)]),
      fun e => e ▸ rfl⟩
  have hR : ∀ i j : Bool × Fin N, (cond i.1 (1 : F) 0 = cond j.1 1 0) ↔ i.1 = j.1 := by
    rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> simp
  have hM : ∀ i j, (∀ k, T i k = T j k) ↔ T i = T j := fun i j => funext_iff.symm
  simp only [lifting_coefficient_condition, compatible_rows, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, true_and, true_implies,
    ne_eq, hR, hM]
  constructor
  · rintro ⟨h, e⟩
    choose g hg using fun p => h (true, p)
    have hg1 : ∀ p, g p = (false, (g p).2) := fun p => Prod.ext (by simpa using (hg p).2.1) rfl
    have inj : Function.Injective fun p => (g p).2 := fun p p' (h' : (g p).2 = (g p').2) => by
      have := ((hg p).2.2 (true, p') (by rw [(hg p).1, (hg p').1, hg1 p, hg1 p', h'])).resolve_right
        fun c => (hg p).2.1 (by rw [← c])
      exact (Prod.ext_iff.1 this).2.symm
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun p => ?_⟩
    have t : T (true, p) = T (false, (g p).2) := (hg p).1.trans (congrArg T (hg1 p))
    exact ⟨t.trans (hT _), by first | exact e _ _ t | exact funext (e _ _ t)⟩
  · rintro ⟨σ, hσ⟩
    have hG : ∀ j, T j = valuation_nat_cast_eq_one_of_ne_zero τ (cond j.1 (σ j.2) j.2) := by
      rintro ⟨(_ | _), q⟩; exacts [hT q, (hσ q).1]
    simp only [hG, wed_100]
    refine ⟨fun i => ⟨(!i.1, cond i.1 (σ i.2) (σ.symm i.2)), ?_⟩, ?_⟩
    · rcases i with ⟨(_ | _), q⟩ <;> refine ⟨by simp, by simp, ?_⟩ <;> rintro ⟨(_ | _), q'⟩ h <;>
        simp_all [σ.injective.eq_iff, Equiv.eq_symm_apply]
    · rintro ⟨(_ | _), x⟩ ⟨(_ | _), y⟩ h <;> intros <;> simp only [cond_true, cond_false, wed_100] at h
      · rw [h]
      · rw [h, (hσ y).2]
      · rw [← h, (hσ x).2]
      · rw [σ.injective h]
lemma exists_coordinatewise_family {n h : ℕ} (eventually_residue_span_bound : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → DifferentialHeightData)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, depends_on_one_coordinate (r · i)) ∧
    joint_weight_filtration (n * (5 * (h + τ) + 3)) L ∧ (∀ x, is_admissible_scalar (L x)) ∧
    ∀ z, differential_height_data (n := n + 1) eventually_residue_span_bound z = ∑ a, L (Sum.elim z a) * IntegralFieldRealization (r (Sum.elim z a)) := by
  haveI : Nonempty (Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ) :=
    ⟨.inl (true, 0, Classical.arbitrary Kv)⟩
  refine ⟨fun y => algebraic_independent_of_adjoin_eq_top (∀ p : Fin n, integral_field_realization_norm_of_coords (fun b => y (.inl (true, p.castSucc, eventually_residue_span_bound b))) * 2 ^ τ +
      integral_field_realization_norm_of_coords (fun t => y (.inr (p.castSucc, t))) <
      integral_field_realization_norm_of_coords (fun b => y (.inl (true, p.succ, eventually_residue_span_bound b))) * 2 ^ τ + integral_field_realization_norm_of_coords (fun t => y (.inr (p.succ, t)))),
    fun y eval_complexity_bound => Sum.elim (Sum.elim (fun b => cond b 1 (cond eval_complexity_bound.1.1 1 0))
      fun t => cond eval_complexity_bound.1.1 (y (.inr (eval_complexity_bound.1.2, t))) (valuation_nat_cast_eq_one_of_ne_zero τ eval_complexity_bound.1.2 t))
      (fun i => y (.inl (eval_complexity_bound.1.1, eval_complexity_bound.1.2, i))) eval_complexity_bound.2,
    ?_, growth_le_of_power_bound (joint_weight_filtration_forall fun p => joint_weight_filtration.coordinatewise_dependence_pair (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
      (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)) (by simp), fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, fun z => ?_⟩
  · rintro ⟨⟨(_ | _), p⟩, ((_ | _) | t) | i⟩ <;> first | exact depends_on_one_coordinate.const _ | exact depends_on_one_coordinate.exists_complex_lattice_realization _
  have hq : ∀ q : Fin (n + 1), (q : ℕ) < 2 ^ τ := fun q => q.2.trans_le hn
  have wed_100 : ∀ q : Fin (n + 1), integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero τ q) = q := fun q => decode_encode_of_lt_two_pow (hq q)
  simp only [differential_height_data, IntegralFieldRealization, indicator_mul_indicator, Sum.elim_inl, Sum.elim_inr]
  symm
  refine h_arg_4220.sum_indicator_unique
    (fun pt => valuation_nat_cast_eq_one_of_ne_zero τ (Tuple.sort (fun q => integral_field_realization_norm_of_coords fun b => z (false, q, eventually_residue_span_bound b)) pt.1) pt.2)
    fun a => ?_
  rw [lifting_sum_coefficients hn (fun j t => cond j.1 (a (j.2, t)) (valuation_nat_cast_eq_one_of_ne_zero τ j.2 t)) (fun _ => rfl)
    fun j k => z (j.1, j.2, k)]
  constructor
  · rintro ⟨hl, σ, hσ⟩
    have hk : ∀ p, (integral_field_realization_norm_of_coords fun b => z (true, p, eventually_residue_span_bound b)) = integral_field_realization_norm_of_coords fun b => z (false, σ p, eventually_residue_span_bound b) :=
      fun p => congrArg integral_field_realization_norm_of_coords (funext fun b => congrFun (hσ p).2 (eventually_residue_span_bound b))
    have ht : ∀ p, (integral_field_realization_norm_of_coords fun t => a (p, t)) = σ p := fun p => by
      rw [show (fun t => a (p, t)) = valuation_nat_cast_eq_one_of_ne_zero τ (σ p) from (hσ p).1, wed_100]
    obtain rfl : σ = Tuple.sort (fun q => integral_field_realization_norm_of_coords fun b => z (false, q, eventually_residue_span_bound b)) :=
      Tuple.eq_sort_iff'.2 (Fin.strictMono_iff_lt_succ.2 fun p =>
      Prod.Lex.toLex_lt_toLex.2 (by
        have := hl p; rw [hk, hk, ht, ht, wedge_derivative_comparison (hq _) (hq _)] at this; exact this))
    exact ⟨funext fun pt => congrFun (hσ pt.1).1 pt.2, fun p i => congrFun (hσ p).2 i⟩
  · rintro ⟨rfl, hs⟩
    refine ⟨fun p => ?_, Tuple.sort (fun q => integral_field_realization_norm_of_coords fun b => z (false, q, eventually_residue_span_bound b)),
      fun p => ⟨rfl, funext (hs p)⟩⟩
    have hk : ∀ p, (integral_field_realization_norm_of_coords fun b => z (true, p, eventually_residue_span_bound b)) =
        integral_field_realization_norm_of_coords fun b => z (false, Tuple.sort (fun q => integral_field_realization_norm_of_coords fun b => z (false, q, eventually_residue_span_bound b)) p, eventually_residue_span_bound b) :=
      fun p => congrArg integral_field_realization_norm_of_coords (funext fun b => hs p (eventually_residue_span_bound b))
    dsimp only
    rw [hk, hk, wed_100, wed_100, wedge_derivative_comparison (hq _) (hq _)]
    exact Prod.Lex.toLex_lt_toLex.1
      ((Tuple.eq_sort_iff' (f := fun q => integral_field_realization_norm_of_coords fun b => z (false, q, eventually_residue_span_bound b))).1 rfl
      Fin.castSucc_lt_succ)
lemma exists_coordinatewise_representation {n h : ℕ} (eventually_residue_span_bound : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → DifferentialHeightData)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, depends_on_one_coordinate (r · i)) ∧ joint_weight_filtration (n * (5 * (h + τ) + 3)) L ∧
    ∀ z, differential_height_data (n := n + 1) eventually_residue_span_bound z = ∑ a, L (Sum.elim z a) * IntegralFieldRealization (r (Sum.elim z a)) := by
  obtain ⟨L, r, h1, h2, -, h3⟩ := exists_coordinatewise_family eventually_residue_span_bound hn; exact ⟨L, r, h1, h2, h3⟩

end
end Ari_102.PolynomialEliminationData
