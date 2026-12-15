module
public import P.ExistsFullRootPresentation_M52794
import P.EstimateOfSingleDepthWeight_M27676
import P.ProjectiveGeneratorsTrdegBound_M88508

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
namespace FiniteIndexSet_2

lemma exists_balanced_coloring (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have hD : 0 < card D := Fintype.card_pos
  have hle : card P ≤ card (D × Fin (card P / card D + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.lt_mul_div_succ _ hD).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h1 : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (Finset.card_le_card_of_injOn (t := (univ : Finset (Fin (card P / card D + 1))))
      (fun p => (e p).2) (fun _ _ => mem_univ _) ?_).trans (by simp)
    intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact e.injective (Prod.ext (hx.trans hy.symm) hxy)
  have h2 := Nat.mul_div_le (card P) (card D)
  have h3 := Nat.mul_le_mul_left (card D) h1
  rw [mul_add, mul_one] at h3
  show card D * #{p | (e p).1 = d} ≤ card P + card D
  omega

def intertwining_operator_comparison (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma intertwining_comparison_monotone (a : ℕ) : Monotone (intertwining_operator_comparison a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => simp [intertwining_operator_comparison]
  | succ l =>
    simp only [intertwining_operator_comparison]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) 1

lemma positive_and_scaled_bounds {a n l : ℕ} (h : intertwining_operator_comparison a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => simp
  | succ m =>
    simp only [intertwining_operator_comparison] at h
    have : a * 2 ^ (m + 1) = 2 * (a * 2 ^ m) := by ring
    omega

lemma exists_period_endomorphism (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), intertwining_operator_comparison a m ≤ n ∧ n < intertwining_operator_comparison a (m + 1) ↔ l = m := by
  by_cases hn : n ≤ 2 ^ j * a
  swap
  · exact ⟨0, fun h => absurd h hn⟩
  have hc : 2 ^ j * a = a * 2 ^ j := mul_comm _ _
  have hex : ∃ l, n < intertwining_operator_comparison a (l + 1) := ⟨j, by simp only [intertwining_operator_comparison]; omega⟩
  have hj : Nat.find hex ≤ j := Nat.find_min' hex (by simp only [intertwining_operator_comparison]; omega)
  have hlo : intertwining_operator_comparison a (Nat.find hex) ≤ n := by
    rcases h : Nat.find hex with _ | k
    · simp [intertwining_operator_comparison]
    · exact not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))
  refine ⟨⟨Nat.find hex, by omega⟩, fun _ m => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have := (intertwining_comparison_monotone a).reflect_lt (lt_of_le_of_lt h1 (Nat.find_spec hex))
    have := Nat.find_min' hex h2
    ext; simp only; omega
  · rintro rfl
    exact ⟨hlo, Nat.find_spec hex⟩

variable [Val]

lemma joint_weight_filtration_bound {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → DifferentialHeightData} (r : J → ι) (h : joint_weight_filtration s Φ) (h' : joint_weight_filtration s' Ψ)
    (blo_104 : card J < 2 ^ w) (hn : n < 2 ^ w) :
    joint_weight_filtration (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have : Nonempty (ι ⊕ Option (Fin w)) := ⟨.inr none⟩
  have hW : ∀ x : ι → F, wt (fun j => x (r j)) < 2 ^ w := fun x =>
    lt_of_le_of_lt (card_filter_le _ _) (by rwa [card_univ])
  have h_linIndep_69 : ∀ q : ι ⊕ Option (Fin w), depends_on_one_coordinate fun x : ι ⊕ Option (Fin w) → F => x q :=
    fun q => ⟨q, id, fun _ => rfl⟩
  have hconst : ∀ c : F, depends_on_one_coordinate fun _ : ι ⊕ Option (Fin w) → F => c :=
    fun c => ⟨.inr none, fun _ => c, fun _ => rfl⟩
  have h1 := joint_weight_filtration_of_coordinate_dependence (J := J) (a := fun (x : ι ⊕ Option (Fin w) → F) j => x (.inl (r j)))
    (o := fun x i => x (.inr (some i)))
    (fun _ => h_linIndep_69 _) (fun _ => h_linIndep_69 _)
  have h2 := h_arg_4220.carry_predicate_weight_bound w (a := fun (x : ι ⊕ Option (Fin w) → F) i => x (.inr (some i)))
    (b := fun _ => valuation_nat_cast_eq_one_of_ne_zero w n) (ci := fun _ => 0)
    (co := fun x => x (.inr none)) (fun _ => h_linIndep_69 _) (fun _ => hconst _) (hconst 0) (h_linIndep_69 _)
  have h3 := joint_weight_filtration_ite (b := fun x : ι ⊕ Option (Fin w) → F => x (.inr none)) (h_linIndep_69 _) (joint_weight_filtration_reindex h Sum.inl)
    (joint_weight_filtration_reindex h' Sum.inl)
  refine joint_weight_filtration.mono (joint_weight_sum (B := Option (Fin w)) (joint_weight_filtration.mul (joint_weight_filtration_and h1 h2) h3))
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) fun x => ?_
  have hei_103 : ¬ ((0 : F) = 1) := by decide
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single (fun o => o.elim (algebraic_independent_of_adjoin_eq_top (wt (fun j => x (r j)) < n)) (valuation_nat_cast_eq_one_of_ne_zero w (wt fun j => x (r j))))]
  · by_cases hc : wt (fun j => x (r j)) < n <;> simp [algebraic_independent_of_adjoin_eq_top, hc, decode_encode_of_lt_two_pow (hW x), decode_encode_of_lt_two_pow hn, hei_103]
  · intro y _ hy
    simp only [algebraic_independent_of_adjoin_eq_top]
    rw [ite_eq_right ?_, zero_mul]
    rintro ⟨e1, e2⟩
    apply hy
    funext o
    cases o with
    | none =>
      simp only [Option.elim, decode_encode_of_lt_two_pow hn, e1, hei_103, and_false, or_false] at e2 ⊢
      by_cases hc : wt (fun j => x (r j)) < n
      · simp only [algebraic_independent_of_adjoin_eq_top, hc, ite_true]; exact e2.2 hc
      · simp only [algebraic_independent_of_adjoin_eq_top, hc, ite_false]
        exact (eq_zero_or_one_2 (y none)).resolve_right fun e => hc (e2.1 e)
    | some i => exact congrFun (tuple_eq_of_code e1) i
  · simp

theorem eventually_transfer_to_alg_closed_fields : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      prime_power_window_condition (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := estimate_of_single_depth_weight
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k blo_104 hk hD => ?_⟩
  have ha : 1 ≤ a := le_trans Fintype.card_pos hD
  have ten_101 : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 l.2), mul_comm]
  have dependent_of_height_axioms : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l => by
    rw [← ten_101 l]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hl := fun l : Fin (j + 1) => hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (by rw [ten_101]; exact blo_104)
    (le_trans (dependent_of_height_axioms l) hk)
  choose monomial_ideal h_loc_15785 h_arg_2739 hcard hinj hpc using hl
  choose cl nonvanishing_on_closed_ball_of_frequently using fun l => exists_balanced_coloring (monomial_ideal l) D
  choose sc aev_102 using fun n => exists_period_endomorphism a j n
  have hwt : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S =>
    le_trans (card_filter_le _ _) (by rw [card_univ]; exact blo_104)
  have h_loc_700 : ∀ S : J → F, intertwining_operator_comparison a (sc (wt S)) ≤ wt S ∧ wt S < intertwining_operator_comparison a ((sc (wt S) : ℕ) + 1) :=
    fun S => (aev_102 _ (hwt S) _).2 rfl
  have hei_109 : ∀ S : J → F, wt S ≤ a * 2 ^ ((sc (wt S)) : ℕ) := fun S => by
    have := (h_loc_700 S).2; simp only [intertwining_operator_comparison] at this; omega
  refine ⟨Σ l : Fin (j + 1), monomial_ideal l, inferInstance, fun S i => ⟨sc (wt S), h_arg_2739 (sc (wt S)) S i⟩,
    fun q => cl q.1 q.2, ?card, ?h_arg_11659, ?exists_bounded_column_map⟩
  case card =>
    rw [Fintype.card_sigma]
    have hg : ∑ l : Fin (j + 1), 2 ^ (l : ℕ) + 1 = 2 ^ (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => 2 ^ l)]
      have := geom_sum_mul_add 1 (j + 1)
      norm_num at this
      exact this
    calc ∑ l, card (monomial_ideal l) ≤ ∑ l : Fin (j + 1), c * (j + 1) * a * 2 ^ (l : ℕ) := by
          gcongr with l
          calc card (monomial_ideal l) ≤ _ := hcard l
            _ ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := by gcongr; omega
            _ = _ := by ring
      _ = c * (j + 1) * a * ∑ l : Fin (j + 1), 2 ^ (l : ℕ) := by rw [Finset.mul_sum]
      _ ≤ c * (j + 1) * a * 2 ^ (j + 1) := by gcongr; omega
      _ = 2 * c * ((j + 1) * (2 ^ j * a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 ^ j * a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case exists_bounded_column_map =>
    intro S d
    show card D * #{i | S i = 1 ∧ cl (sc (wt S)) (h_arg_2739 (sc (wt S)) S i) = d} ≤ _
    have h1 : #{i | S i = 1 ∧ cl (sc (wt S)) (h_arg_2739 (sc (wt S)) S i) = d} ≤ #{p | cl (sc (wt S)) p = d} := by
      refine Finset.card_le_card_of_injOn (fun i => h_arg_2739 (sc (wt S)) S i) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
        exact hi.2
      · intro i hi i' hi' e
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
        exact hinj _ S (hei_109 S) hi.1 hi'.1 e
    have h3 := positive_and_scaled_bounds (h_loc_700 S).1
    calc card D * #{i | S i = 1 ∧ cl (sc (wt S)) (h_arg_2739 (sc (wt S)) S i) = d}
        ≤ card D * #{p | cl (sc (wt S)) p = d} := Nat.mul_le_mul_left _ h1
      _ ≤ card (monomial_ideal (sc (wt S))) + card D := nonvanishing_on_closed_ball_of_frequently _ d
      _ ≤ c * (j - (sc (wt S) : ℕ) + 1) * (a * 2 ^ ((sc (wt S)) : ℕ)) + a := add_le_add (hcard _) hD
      _ ≤ c * (j + 1) * (2 * wt S + a) + (j + 1) * (2 * wt S + a) := by
          gcongr
          · omega
          · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      _ = (c + 1) * ((j + 1) * (2 * wt S + a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 * wt S + a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case h_arg_11659 =>
    refine ⟨fun S _ i hi i' hi' e => hinj _ S (hei_109 S) hi hi' (eq_of_heq (Sigma.mk.inj_iff.1 e).2), ?_⟩
    set M := (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) with hM
    have hM1 : card J + k + 3 ≤ 4 * M := by
      have e0 : 1 ≤ 2 ^ j * a := le_trans ha (Nat.le_mul_of_pos_left _ (by positivity))
      have e1 : 2 ^ j * a ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e2 : card Kv + k + j + 1 ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have spe_100 : 2 ^ j * a * (card Kv + k + j + 1) ≤ M := by
        rw [hM, show (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) =
          (j + 1) * (2 ^ j * a * (card Kv + k + j + 1)) by ring]
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h_linIndep_69 : ∀ q : J ⊕ (J ⊕ (Σ l : Fin (j + 1), monomial_ideal l)) × Kv,
        depends_on_one_coordinate fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), monomial_ideal l)) × Kv → F => x q := fun q => ⟨q, id, fun _ => rfl⟩
    have int_109 : ∀ l : Fin (j + 1), joint_weight_filtration (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), monomial_ideal l)) × Kv → F =>
        algebraic_independent_of_adjoin_eq_top (∀ (p : monomial_ideal l) (transfer_of_algebraic_independent_images : Kv), x (.inr (.inr ⟨l, p⟩, transfer_of_algebraic_independent_images)) = 0) := fun l => by
      refine growth_le_of_power_bound (joint_weight_filtration_forall fun p => joint_weight_filtration_forall fun transfer_of_algebraic_independent_images => joint_weight_filtration_ternary (h_linIndep_69 (.inr (.inr ⟨l, p⟩, transfer_of_algebraic_independent_images)))
        (h_linIndep_69 (.inr (.inr ⟨l, p⟩, transfer_of_algebraic_independent_images))) (h_linIndep_69 (.inr (.inr ⟨l, p⟩, transfer_of_algebraic_independent_images))) (fun b _ _ => b = 0)) ?_
      calc card (monomial_ideal l) * (card Kv * 1) ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by
            refine Nat.mul_le_mul ((hcard l).trans ?_) (by omega)
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (dependent_of_height_axioms l)
        _ = c * M := by rw [hM]; ring
    have hF : ∀ l : Fin (j + 1), joint_weight_filtration (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), monomial_ideal l)) × Kv → F =>
        algebraic_independent_of_adjoin_eq_top (wt (fun i => x (.inl i)) ≤ a * 2 ^ (l : ℕ) ∧ ∀ (p : monomial_ideal l) (transfer_of_algebraic_independent_images : Kv),
          x (.inr (.inr ⟨l, p⟩, transfer_of_algebraic_independent_images)) = ∑ i, algebraic_independent_of_adjoin_eq_top (x (.inl i) = 1 ∧ h_arg_2739 l (fun i => x (.inl i)) i = p) *
            x (.inr (.inl i, transfer_of_algebraic_independent_images))) := fun l => by
      refine growth_le_of_power_bound (joint_weight_filtration_reindex (hpc l) (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) ?_
      rw [ten_101 l]
      calc c * (j - (l : ℕ) + 1) * (2 ^ j * a) * (card Kv + k + (j - (l : ℕ)) + 1)
          ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by gcongr <;> omega
        _ = c * M := by rw [hM]; ring
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have h5 := Nat.one_le_two_pow (n := k)
    have hw1 : card J < 2 ^ (k + 2) := by omega
    have exists_norm_reduction : ∀ l : Fin (j + 1), intertwining_operator_comparison a ((l : ℕ) + 1) < 2 ^ (k + 2) := fun l => by
      have := dependent_of_height_axioms l; simp only [intertwining_operator_comparison]; omega
    have hw0 : ∀ l : Fin (j + 1), intertwining_operator_comparison a l < 2 ^ (k + 2) := fun l =>
      lt_of_le_of_lt (intertwining_comparison_monotone a (Nat.le_succ _)) (exists_norm_reduction l)
    have hT := fun l : Fin (j + 1) => growth_le_of_power_bound (joint_weight_filtration_bound (w := k + 2) (n := intertwining_operator_comparison a ((l : ℕ) + 1)) Sum.inl
      (joint_weight_filtration_bound (w := k + 2) (n := intertwining_operator_comparison a l) Sum.inl (int_109 l) (hF l) hw1 (hw0 l)) (int_109 l) hw1 (exists_norm_reduction l))
      (s' := (210 * c + 88000) * M) (by
        have e : (210 * c + 88000) * M = 210 * (c * M) + 88000 * M := by ring
        rw [e]; omega)
    refine joint_weight_filtration.mono (joint_weight_filtration_prod hT) (le_of_eq (by rw [Fintype.card_fin, hM]; ring)) fun x => ?_
    have hS := h_loc_700 (fun i => x (.inl i))
    refine (Finset.prod_congr rfl (g := fun l : Fin (j + 1) => (algebraic_independent_of_adjoin_eq_top (∀ (p : monomial_ideal l) (transfer_of_algebraic_independent_images : Kv),
        x (.inr (.inr ⟨l, p⟩, transfer_of_algebraic_independent_images)) = exists_full_root_presentation (fun i => x (.inl i))
          (fun i => (⟨sc (wt fun i => x (.inl i)), h_arg_2739 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
            Σ l : Fin (j + 1), monomial_ideal l)) (fun i => x (.inr (.inl i, transfer_of_algebraic_independent_images))) ⟨l, p⟩) : DifferentialHeightData)) fun l _ => ?_).trans ?_
    · by_cases hl : sc (wt fun i => x (.inl i)) = l
      · subst hl
        rw [ite_eq_left hS.2, ite_eq_right (not_lt.2 hS.1)]
        congr 1
        apply propext
        simp only [hei_109 (fun i => x (.inl i)), true_and, exists_full_root_presentation, Sigma.mk.inj_iff, heq_eq_eq]
      · have hz : ∀ (p : monomial_ideal l) (transfer_of_algebraic_independent_images : Kv), exists_full_root_presentation (fun i => x (.inl i))
            (fun i => (⟨sc (wt fun i => x (.inl i)), h_arg_2739 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
              Σ l : Fin (j + 1), monomial_ideal l)) (fun i => x (.inr (.inl i, transfer_of_algebraic_independent_images))) ⟨l, p⟩ = 0 :=
          fun p transfer_of_algebraic_independent_images => root_presentation_eq_zero fun i _ e => hl (congrArg Sigma.fst e)
        simp only [hz]
        by_cases h1 : wt (fun i => x (.inl i)) < intertwining_operator_comparison a ((l : ℕ) + 1)
        · rw [ite_eq_left h1, ite_eq_left (not_le.1 fun h => hl ((aev_102 _ (hwt _) l).1 ⟨h, h1⟩))]
        · rw [ite_eq_right h1]
    · rw [← residual_independence_product_formula]
      congr 1
      apply propext
      simp only [true_and, Sigma.forall]

end FiniteIndexSet_2
end
end Ari_102.PolynomialEliminationData
