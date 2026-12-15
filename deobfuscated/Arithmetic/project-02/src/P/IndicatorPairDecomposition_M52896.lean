module

public import P.EventFunctionalMono_M53102
public import P.Core_M53727
public import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace Ari_102
set_option warn.classDefReducibility false

def prime_measure_index.evaluate_linear_data (n : prime_measure_index) (j : ℕ) : indexed_three_by_three_matrix := Nat.pair (Nat.pair n.1 n.2) j
def prime_measure_index.inp_100 (k : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) (n : prime_measure_index) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.evaluate_linear_data j) : ℕ) * 2 ^ (k - 1 - j)

namespace FiniteIntegration
def binary_vector_equiv_fin (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem indicator_pair_apply (k : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) (n : prime_measure_index) :
    prime_measure_index.inp_100 k ω n = binary_vector_equiv_fin k fun j => ω (n.evaluate_linear_data j) := by
  rw [prime_measure_index.inp_100, binary_vector_equiv_fin, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Finset.sum_range_reflect,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁ : k - 1 - (k - 1 - j) = j := by omega
  have e₂ : k - 1 - j = j.rev := by rw [Fin.val_rev]; omega
  rw [e₁, e₂]
  rfl

theorem mixed_radix_lt (k : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) (n : prime_measure_index) : prime_measure_index.inp_100 k ω n < 2 ^ k := by
  rw [indicator_pair_apply]; exact Fin.is_lt _
end FiniteIntegration

theorem prime_measure_index.dyadic_prefix_ratio_lt_size (k : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) (n : prime_measure_index) :
    SizedAtLeastTwo.size n * prime_measure_index.inp_100 k ω n / 2 ^ k < SizedAtLeastTwo.size n :=
  Nat.div_lt_of_lt_mul (by
    rw [mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left (FiniteIntegration.mixed_radix_lt k ω n) (Nat.pos_of_ne_zero (NeZero.ne _)))
def prime_measure_index.approx (k : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) : local_residue_space prime_measure_index := fun n => ⟨_, prime_measure_index.dyadic_prefix_ratio_lt_size k ω n⟩
def prime_measure_index.lie_100 (k : ℕ) (I : Finset prime_measure_index) : Finset indexed_three_by_three_matrix := I.biUnion fun n => (Finset.range k).image n.evaluate_linear_data
def configuration_space.pull (k : ℕ) (x : configuration_space prime_measure_index) : configuration_space indexed_three_by_three_matrix :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (prime_measure_index.approx k) (x t)

namespace FiniteIntegration
open complex_function_condition_2
variable {I I' : Finset prime_measure_index} {J : Finset indexed_three_by_three_matrix} {k k' : ℕ}

theorem evaluate_linear_data_injective {n n' : prime_measure_index} {j j' : ℕ} (h : n.evaluate_linear_data j = n'.evaluate_linear_data j') : n = n' ∧ j = j' := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h₃, h₄⟩ := Nat.pair_eq_pair.1 h₁
  exact ⟨Prod.ext h₃ h₄, h₂⟩

theorem mem_coordinate_image_iff {b : indexed_three_by_three_matrix} : b ∈ prime_measure_index.lie_100 k I ↔ ∃ n ∈ I, ∃ j < k, n.evaluate_linear_data j = b := by
  simp [prime_measure_index.lie_100]

theorem lie_word_functional_mono_1 (hk : k ≤ k') (hI : I ⊆ I') : prime_measure_index.lie_100 k I ⊆ prime_measure_index.lie_100 k' I' := fun _ hb =>
  let ⟨n, hn, j, hj, e⟩ := mem_coordinate_image_iff.1 hb
  mem_coordinate_image_iff.2 ⟨n, hI hn, j, hj.trans_le hk, e⟩

theorem valuation_setoid_le_comap (blo_104 : prime_measure_index.lie_100 k I ⊆ J) : exists_integral_tuple_of_valuation_bound J ≤ Setoid.comap (prime_measure_index.approx k) (exists_integral_tuple_of_valuation_bound I) := by
  intro ω ω' e
  refine coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => Fin.ext ?_
  have : prime_measure_index.inp_100 k ω n = prime_measure_index.inp_100 k ω' n := Finset.sum_congr rfl fun j hj => by
    rw [coefficient_order_condition.invariant_pair_approximation_iff.1 e _ (blo_104 (mem_coordinate_image_iff.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  simp only [prime_measure_index.approx, this]

def finite_event_weight {N : Type} [SizedAtLeastTwo N] [DecidableEq N] (J : Finset N) (p : local_residue_space N → Prop) : ℝ :=
  thi_100 fun a : (n : J) → Fin (SizedAtLeastTwo.size (n : N)) => p (exists_countable_compatible_extension J a)

theorem prod_indicator_pair (blo_104 : prime_measure_index.lie_100 k I ⊆ J) (p : prime_measure_index → ℕ → Prop) :
    finite_event_weight J (fun ω => ∀ n ∈ I, p n (prime_measure_index.inp_100 k ω n)) = ∏ n ∈ I, thi_100 fun d : Fin (2 ^ k) => p n d := by
  have mem : ∀ (n : I) (j : Fin k), (n : prime_measure_index).evaluate_linear_data j ∈ J := fun n j => blo_104 (mem_coordinate_image_iff.2 ⟨n, n.2, j, j.2, rfl⟩)
  let e : I × Fin k → J := fun q => ⟨_, mem q.1 q.2⟩
  have inj : Function.Injective e := fun q q' h =>
    have := evaluate_linear_data_injective (congrArg Subtype.val h)
    Prod.ext (Subtype.ext this.1) (Fin.ext this.2)
  let f : (J → Fin 2) →+ (I → Fin k → Fin 2) := ⟨⟨fun a n j => a (e (n, j)), rfl⟩, fun _ _ => rfl⟩
  have surj : Function.Surjective f := fun u =>
    ⟨Function.extend e (fun q => u q.1 q.2) 0, funext₂ fun n j => inj.extend_apply (fun q => u q.1 q.2) 0 (n, j)⟩
  rw [← Finset.prod_coe_sort I]
  simp only [fun n : I => (invariant_under_equiv (binary_vector_equiv_fin k) fun d => p n d).symm]
  rw [← uniform_probability_forall, ← uniform_probability_equiv f surj]
  refine frame_matrix_congr fun a => ?_
  refine Subtype.forall'.trans (forall_congr' fun n => ?_)
  rw [indicator_pair_apply]
  have : (fun j : Fin k => exists_countable_compatible_extension J a ((n : prime_measure_index).evaluate_linear_data j)) = f a n := funext fun j => dite_eq_left (mem n j)
  rw [this]

theorem uniform_probability_floor_eq {q m c : ℕ} (hm : 0 < m) (hc : c < q) : thi_100 (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have key : ∀ a d : ℕ, ⌈(a / q : ℝ) * m⌉₊ ≤ d ↔ a ≤ q * d / m := fun a d => by
    rw [Nat.ceil_le, Nat.le_div_iff_mul_le hm, div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm q]
    norm_cast
  have le : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := Nat.ceil_mono (by gcongr; omega)
  have top : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m := (key _ _).2 (by rw [Nat.mul_div_cancel _ hm]; omega)
  rw [field_realization_eq_coordinates, Fintype.card_fin, ← sub_div, ← Nat.cast_sub le, ← Nat.card_Ico]
  congr 2
  refine Finset.card_bij (fun d _ => (d : ℕ)) (fun d hd => ?_) (fun _ _ _ _ e => Fin.ext e) fun d hd => ?_
  · rw [Finset.mem_Ico, ← not_le, key, key, (Finset.mem_filter.1 hd).2]
    omega
  · have hd' := Finset.mem_Ico.1 hd
    refine ⟨⟨d, hd'.2.trans_le top⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← not_le, key, key] at hd'
    change q * d / m = c
    omega

theorem tendsto_dyadic_probability {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => thi_100 fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have pow : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lim : ∀ a : ℕ, Tendsto (fun k : ℕ => (⌈(a / q : ℝ) * (2 ^ k : ℕ)⌉₊ : ℝ) / (2 ^ k : ℕ)) atTop
      (𝓝 (a / q)) := fun a => (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp pow
  simp only [fun k => uniform_probability_floor_eq (Nat.two_pow_pos k) hc]
  convert (lim (c + 1)).sub (lim c) using 2
  push_cast
  ring

theorem tendsto_inverse_card (I : Finset prime_measure_index) (h_loc_16306 : local_residue_space prime_measure_index) :
    Tendsto (fun k => finite_event_weight (prime_measure_index.lie_100 k I) fun ω => exists_integral_tuple_of_valuation_bound I (prime_measure_index.approx k ω) h_loc_16306) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))))) := by
  have : ∀ k, (finite_event_weight (prime_measure_index.lie_100 k I) fun ω => exists_integral_tuple_of_valuation_bound I (prime_measure_index.approx k ω) h_loc_16306) =
      ∏ n ∈ I, thi_100 fun d : Fin (2 ^ k) => SizedAtLeastTwo.size n * d / 2 ^ k = h_loc_16306 n := fun k => by
    rw [← prod_indicator_pair subset_rfl fun n d => SizedAtLeastTwo.size n * d / 2 ^ k = h_loc_16306 n]
    exact frame_matrix_congr fun a => coefficient_order_condition.invariant_pair_approximation_iff.trans (forall₂_congr fun n _ => Fin.ext_iff)
  simp only [this]
  convert tendsto_finsetProd I fun n _ => tendsto_dyadic_probability (h_loc_16306 n).2 using 2
  rw [← Finset.prod_coe_sort I]
  simp

theorem dyadic_prefix_succ (k : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) (n : prime_measure_index) :
    prime_measure_index.inp_100 (k + 1) ω n = 2 * prime_measure_index.inp_100 k ω n + ω (n.evaluate_linear_data k) := by
  rw [prime_measure_index.inp_100, Finset.sum_range_succ, prime_measure_index.inp_100, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : k + 1 - 1 - j = k - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
    rw [this]
    ring
  · simp

theorem dyadic_prefix_extension_lt (k i : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) (n : prime_measure_index) : prime_measure_index.inp_100 k ω n * 2 ^ i ≤ prime_measure_index.inp_100 (k + i) ω n ∧
    prime_measure_index.inp_100 (k + i) ω n < (prime_measure_index.inp_100 k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (ω (n.evaluate_linear_data (k + i)) : ℕ) < 2 := Fin.is_lt _
    rw [← add_assoc, dyadic_prefix_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    omega

theorem card_changes_le_final_value {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (Nat.le_succ m)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact (Finset.card_insert_le _ _).trans (by simp only [Nat.succ_eq_add_one] at this; omega)
    · exact ih.trans this

theorem probability_approx_ne_le (hk : k ≤ k') {n : prime_measure_index} (blo_104 : prime_measure_index.lie_100 k {n} ⊆ J) :
    finite_event_weight J (fun ω => prime_measure_index.approx k ω n ≠ prime_measure_index.approx k' ω n) ≤ SizedAtLeastTwo.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  set f : ℕ → ℕ := fun d => SizedAtLeastTwo.size n * d / 2 ^ k with hf
  have mono : Monotone f := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have scale : ∀ d, f d = SizedAtLeastTwo.size n * (d * 2 ^ i) / 2 ^ (k + i) := fun d => by
    rw [pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos i)]
  calc finite_event_weight J (fun ω => prime_measure_index.approx k ω n ≠ prime_measure_index.approx (k + i) ω n)
      ≤ finite_event_weight J fun ω => ∀ n' ∈ ({n} : Finset prime_measure_index), f (prime_measure_index.inp_100 k ω n') ≠ f (prime_measure_index.inp_100 k ω n' + 1) := by
        refine event_functional_mono fun a ne n' hn' e => ne (Fin.ext ?_)
        obtain rfl := Finset.mem_singleton.1 hn'
        obtain ⟨h₁, h₂⟩ := dyadic_prefix_extension_lt k i (exists_countable_compatible_extension J a) n'
        refine le_antisymm ((scale _).trans_le ?_) (le_trans ?_ ((scale _).symm.trans e.symm).le)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₁)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂.le)
    _ = thi_100 fun d : Fin (2 ^ k) => f d ≠ f (d + 1) := by
        rw [prod_indicator_pair blo_104 fun _ d => f d ≠ f (d + 1), Finset.prod_singleton]
    _ ≤ SizedAtLeastTwo.size n / 2 ^ k := by
        have := card_changes_le_final_value mono (2 ^ k)
        rw [show f (2 ^ k) = SizedAtLeastTwo.size n from Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Finset.card_filter, Finset.sum_range, ← Finset.card_filter] at this
        rw [field_realization_eq_coordinates, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        gcongr

theorem approximation_error_le_card_div_pow (hk : k ≤ k') (blo_104 : prime_measure_index.lie_100 k I ⊆ J) :
    finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (prime_measure_index.approx k ω) (prime_measure_index.approx k' ω)) ≤ (∑ n ∈ I, SizedAtLeastTwo.size n : ℝ) / 2 ^ k := by
  rw [Finset.sum_div]
  refine le_trans (event_functional_mono fun a h => ?_) ((finite_union_le_sum I fun n a =>
    prime_measure_index.approx k (exists_countable_compatible_extension J a) n ≠ prime_measure_index.approx k' (exists_countable_compatible_extension J a) n).trans (Finset.sum_le_sum fun n hn =>
      probability_approx_ne_le hk ((lie_word_functional_mono_1 le_rfl (Finset.singleton_subset_iff.2 hn)).trans blo_104)))
  simpa [coefficient_order_condition.invariant_pair_approximation_iff] using h

end FiniteIntegration
end Ari_102
