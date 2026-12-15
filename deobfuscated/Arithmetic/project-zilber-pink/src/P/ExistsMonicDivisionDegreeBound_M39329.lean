module
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.Core_M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
open weighted_atlas_transform Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def bounded_aeval_of_common_denominator (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem mem_iff_eval_unit_mem {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ bounded_aeval_of_common_denominator A := Iff.rfl
theorem complexity_bound_mono {A B : M.Sub Unit} (h : A ≤ B) : bounded_aeval_of_common_denominator A ≤ bounded_aeval_of_common_denominator B := fun _ hx => h hx

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def exists_unique_power_series_lift (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def exists_monic_division_degree_bound (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem co_eq_zero_of_length_le {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem integral_matrix_hypotheses_of_galois {e : ℕ} (f : Fin e → M.W) : arithmeticAction_1 M.W (ev K e) f () = ∑ i, f i := by
  simp [binary_map_apply_eq_sum, ev]

theorem co_zero_eq_sum {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem arithmetic_action_eq_tail_sum {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    arithmeticAction_1 M.W (exists_monic_division_degree_bound K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by
  simp only [binary_map_apply_eq_sum, exists_monic_division_degree_bound]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

private theorem sum_choose_cutoff {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : ∑ x ∈ Finset.range m, (if k + x < k then (k + x).choose j else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [Finset.sum_range_add, h2, add_zero, Finset.sum_congr rfl fun i hi =>
    (by simp [Finset.mem_range.1 hi] : (if i < k then i.choose j else 0) = i.choose j)]
  clear hk h2
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

theorem co_action_eq_succ {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (arithmeticAction_1 M.W (exists_monic_division_degree_bound K e) f) = co (j + 1) f := by
  simp only [co, arithmetic_action_eq_tail_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_choose_cutoff (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem eq_zero_of_action_zero {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : arithmeticAction_1 M.W (exists_monic_division_degree_bound K e) f = 0) : f = 0 := by
  have S : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ (k : ℕ) then f k else 0) = 0 := by
    rintro (_ | m)
    · simpa using h₀
    · by_cases hm : m < e
      · have := congrFun h ⟨m, hm⟩
        rw [arithmetic_action_eq_tail_sum] at this
        simpa only [Nat.add_one_le_iff, Pi.zero_apply] using this
      · exact Finset.sum_eq_zero fun k _ => by simp; omega
  funext i
  have := (S i).trans (S (i + 1)).symm
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at this
  · simpa using this
  · intro k _ hk
    have : (k : ℕ) ≠ i := fun e => hk (Fin.ext e)
    split_ifs <;> first | omega | simp
  · simp

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def FilteredRationalSection (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  deriv_eq_sum_of_weighted_sum (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (deriv_eq_sum_of_weighted_sum fun j : Fin e => P (l - j)).exi_108 (exists_unique_power_series_lift K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (FilteredRationalSection A A' P e l).map (ev K e)

variable {A A' P}
theorem coefficient_filtration_bound {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (FilteredRationalSection A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ bounded_aeval_of_common_denominator (A i) ∧ f i ∈ bounded_aeval_of_common_denominator (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ bounded_aeval_of_common_denominator (P (l - j)) := by
  change f ∈ (deriv_eq_sum_of_weighted_sum _).1 ∧ arithmeticAction_1 M.W (exists_unique_power_series_lift K e) f ∈ (deriv_eq_sum_of_weighted_sum _).1 ↔ _
  rw [mem_coordinate_product_iff, mem_coordinate_product_iff]
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h j => h j⟩
  by_cases hj : j < e
  · exact h ⟨j, hj⟩
  · rw [co_eq_zero_of_length_le (not_lt.1 hj)]
    exact zero_mem _

theorem mem_denominator_iff_exists_section_sum {e : ℕ} {l : ℤ} {y : M.W} : y ∈ bounded_aeval_of_common_denominator (Val A A' P e l) ↔ ∃ f ∈ (FilteredRationalSection A A' P e l).1, ∑ i, f i = y := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, (integral_matrix_hypotheses_of_galois f).symm.trans (congrFun h ())⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, funext fun _ => integral_matrix_hypotheses_of_galois f⟩

theorem val_le_section (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := by
  rintro _ ⟨f, hf, rfl⟩
  have := (coefficient_filtration_bound.1 hf).2 0
  rw [co_zero_eq_sum, Nat.cast_zero, sub_zero] at this
  rw [mem_iff_eval_unit_mem, integral_matrix_hypotheses_of_galois]
  exact this

theorem filtered_section_eq_bot {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : FilteredRationalSection A A' P e l = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (funext fun i => ?_)
  have : (fun _ : Unit => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (coefficient_filtration_bound.1 hf).1 i
  rw [h i i.2] at this
  exact congrFun ((Submodule.mem_bot K).1 this) ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem action_mem_pred_filtration {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (FilteredRationalSection A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    arithmeticAction_1 M.W (exists_monic_division_degree_bound K e) f ∈ (FilteredRationalSection A A' P e (l - 1)).1 := by
  have hf' := coefficient_filtration_bound.1 hf
  refine coefficient_filtration_bound.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  ·
    have hs : arithmeticAction_1 M.W (exists_monic_division_degree_bound K e) f i = -∑ k : Fin (e + 1), if (k : ℕ) ≤ i then f k else 0 := by
      rw [arithmetic_action_eq_tail_sum, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> first | omega | simp).trans h₀
    rw [hs]
    refine neg_mem (Submodule.sum_mem _ fun k _ => ?_)
    split_ifs with hk
    · exact complexity_bound_mono (hA hk) (hf'.1 k).1
    · exact zero_mem _
  · rw [arithmetic_action_eq_tail_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    split_ifs with hk
    · exact complexity_bound_mono (hA' (by omega)) (hf'.1 k).2
    · exact zero_mem _
  · rw [co_action_eq_succ, show l - 1 - (j : ℤ) = l - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hf'.2 (j + 1)

theorem filtered_section_pred_bound (e : ℕ) (l : ℤ) :
    eta_100 (FilteredRationalSection A A' P (e + 1) l) ≤ eta_100 (Val A A' P (e + 1) l) + eta_100 (FilteredRationalSection A A' P e (l - 1)) := by
  set S := FilteredRationalSection A A' P (e + 1) l
  set Z := S ⊓ int_102.Sub.exi_108 (ev K (e + 1)) ⊥
  have h0 : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (integral_matrix_hypotheses_of_galois f).symm.trans (congrFun ((Submodule.mem_bot K).1 hf.2) ())
  have int_109 : Z ⊓ int_102.Sub.exi_108 (exists_monic_division_degree_bound K e) ⊥ = ⊥ :=
    eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (eq_zero_of_action_zero (h0 f hf.1) ((Submodule.mem_bot K).1 hf.2))
  rw [weight_eq_map_add_inf_ker (ev K (e + 1)) S, weight_eq_map_add_inf_ker (exists_monic_division_degree_bound K e) Z, int_109, bottom_weight_eq_zero, add_zero]
  refine add_le_add le_rfl (ratio_multiplier_mono ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact action_mem_pred_filtration hA hA' hf.1 (h0 f hf)

theorem rank_val_le_sum {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    eta_100 (FilteredRationalSection A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, eta_100 (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => rw [Finset.sum_range_zero, add_zero, filtered_section_eq_bot h, bottom_weight_eq_zero]
  | succ t ih =>
    have key : eta_100 (FilteredRationalSection A A' P (e + (t + 1)) l) ≤ eta_100 (Val A A' P (e + (t + 1)) l) + eta_100 (FilteredRationalSection A A' P (e + t) (l - 1)) :=
      filtered_section_pred_bound hA hA' (e + t) l
    rw [Finset.sum_range_succ']
    have hs : ∀ s ∈ Finset.range t, eta_100 (Val A A' P (e + (t + 1 - (s + 1))) (l - ((s + 1 : ℕ) : ℤ))) =
        eta_100 (Val A A' P (e + (t - s)) (l - 1 - s)) := fun s _ => by
      rw [show t + 1 - (s + 1) = t - s by omega, show l - ((s + 1 : ℕ) : ℤ) = l - 1 - s by push_cast; ring]
    rw [Finset.sum_congr rfl hs, Nat.sub_zero, Nat.cast_zero, sub_zero]
    linarith [ih (l - 1)]

end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
