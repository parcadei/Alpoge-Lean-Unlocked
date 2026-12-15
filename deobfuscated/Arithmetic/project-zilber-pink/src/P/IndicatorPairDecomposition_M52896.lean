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
  rw [prime_measure_index.inp_100, Finset.sum_range fun j => (ω (n.evaluate_linear_data j) : ℕ) * 2 ^ (k - 1 - j), binary_vector_equiv_fin,
      Equiv.trans_apply,
    finFunctionFinEquiv_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  show _ = (ω (n.evaluate_linear_data (Fin.rev (Fin.rev j) : ℕ)) : ℕ) * 2 ^ (Fin.rev j : ℕ)
  rw [Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

theorem mixed_radix_lt (k : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) (n : prime_measure_index) : prime_measure_index.inp_100 k ω n < 2 ^ k :=
  indicator_pair_apply k ω n ▸ Fin.isLt _
end FiniteIntegration

theorem prime_measure_index.dyadic_prefix_ratio_lt_size (k : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) (n : prime_measure_index) :
    SizedAtLeastTwo.size n * prime_measure_index.inp_100 k ω n / 2 ^ k < SizedAtLeastTwo.size n := by
  have h2 := SizedAtLeastTwo.two_le n
  have hd := FiniteIntegration.mixed_radix_lt k ω n
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by nlinarith)

def prime_measure_index.approx (k : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) : local_residue_space prime_measure_index := fun n => ⟨_, prime_measure_index.dyadic_prefix_ratio_lt_size k ω n⟩
def prime_measure_index.lie_100 (k : ℕ) (I : Finset prime_measure_index) : Finset indexed_three_by_three_matrix := I.biUnion fun n =>
    (Finset.range k).image n.evaluate_linear_data
def configuration_space.pull (k : ℕ) (x : configuration_space prime_measure_index) : configuration_space indexed_three_by_three_matrix :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (prime_measure_index.approx k) (x t)

namespace FiniteIntegration
open complex_function_condition_2
variable {I I' : Finset prime_measure_index} {J : Finset indexed_three_by_three_matrix} {k k' : ℕ}

theorem evaluate_linear_data_injective {n n' : prime_measure_index} {j j' : ℕ} (h : n.evaluate_linear_data j = n'.evaluate_linear_data j') : n = n' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h1
  exact ⟨Prod.ext h3 h4, h2⟩

theorem mem_coordinate_image_iff {b : indexed_three_by_three_matrix} : b ∈ prime_measure_index.lie_100 k I ↔ ∃ n ∈ I, ∃ j < k, n.evaluate_linear_data j = b := by
  simp only [prime_measure_index.lie_100, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

theorem lie_word_functional_mono_1 (hk : k ≤ k') (hI : I ⊆ I') : prime_measure_index.lie_100 k I ⊆ prime_measure_index.lie_100 k' I' := by
  intro b hb
  obtain ⟨n, hn, j, hj, rfl⟩ := mem_coordinate_image_iff.1 hb
  exact mem_coordinate_image_iff.2 ⟨n, hI hn, j, hj.trans_le hk, rfl⟩

theorem valuation_setoid_le_comap (blo_104 : prime_measure_index.lie_100 k I ⊆ J) : exists_integral_tuple_of_valuation_bound J ≤
    Setoid.comap (prime_measure_index.approx k) (exists_integral_tuple_of_valuation_bound I) := by
  intro ω ω' h
  rw [Setoid.comap_rel, coefficient_order_condition.invariant_pair_approximation_iff]
  intro n hn
  have hd : prime_measure_index.inp_100 k ω n = prime_measure_index.inp_100 k ω' n :=
    Finset.sum_congr rfl fun j hj => by
      rw [coefficient_order_condition.invariant_pair_approximation_iff.1 h _ (blo_104 (mem_coordinate_image_iff.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  exact Fin.ext (by simp only [prime_measure_index.approx, hd])

def finite_event_weight {N : Type} [SizedAtLeastTwo N] [DecidableEq N] (J : Finset N) (p : local_residue_space N → Prop) : ℝ :=
  thi_100 fun a : (n : J) → Fin (SizedAtLeastTwo.size (n : N)) => p (exists_countable_compatible_extension J a)

private def restrict_block_coordinates (blo_104 : prime_measure_index.lie_100 k I ⊆ J) : (J → Fin 2) →+ (I → Fin k → Fin 2) where
  toFun a i j := a ⟨i.1.evaluate_linear_data j, blo_104 (mem_coordinate_image_iff.2 ⟨i.1, i.2, j, j.2, rfl⟩)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem symplectic_block_estimate (blo_104 : prime_measure_index.lie_100 k I ⊆ J) : Function.Surjective (restrict_block_coordinates blo_104) := by
  intro c
  have hinj : Function.Injective fun p : I × Fin k =>
      (⟨p.1.1.evaluate_linear_data p.2, blo_104 (mem_coordinate_image_iff.2 ⟨p.1.1, p.1.2, p.2, p.2.2, rfl⟩)⟩ : J) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨h1, h2⟩ := evaluate_linear_data_injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
  obtain ⟨a, ha⟩ := hinj.surjective_comp_right fun p => c p.1 p.2
  exact ⟨a, funext fun i => funext fun j => congrFun ha (i, j)⟩

private theorem compatible_extension_apply_1 (blo_104 : prime_measure_index.lie_100 k I ⊆ J) (a : J → Fin 2) (i : I) :
    prime_measure_index.inp_100 k (exists_countable_compatible_extension J a) i = binary_vector_equiv_fin k (restrict_block_coordinates blo_104 a i) := by
  rw [indicator_pair_apply]
  congr 2
  funext j
  have hb : (i : prime_measure_index).evaluate_linear_data j ∈ J := blo_104 (mem_coordinate_image_iff.2 ⟨i.1, i.2, j, j.2, rfl⟩)
  simp [exists_countable_compatible_extension, restrict_block_coordinates, hb]

private theorem card_filter_fin_eq_range (m : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    #(univ.filter fun d : Fin m => g d) = #((range m).filter g) := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
  rfl

theorem prod_indicator_pair (blo_104 : prime_measure_index.lie_100 k I ⊆ J) (p : prime_measure_index → ℕ → Prop) :
    finite_event_weight J (fun ω => ∀ n ∈ I, p n (prime_measure_index.inp_100 k ω n)) = ∏ n ∈ I, thi_100 fun d : Fin (2 ^ k) =>
        p n d := by
  show thi_100 (fun a : J → Fin 2 => ∀ n ∈ I, p n (prime_measure_index.inp_100 k (exists_countable_compatible_extension J a) n)) = _
  have key : ∀ a : J → Fin 2, (∀ n ∈ I, p n (prime_measure_index.inp_100 k (exists_countable_compatible_extension J a) n)) ↔
      ∀ i : I, p i (binary_vector_equiv_fin k (restrict_block_coordinates blo_104 a i)) := fun a =>
    ⟨fun h i => compatible_extension_apply_1 blo_104 a i ▸ h i i.2, fun h n hn =>
        compatible_extension_apply_1 blo_104 a ⟨n, hn⟩ ▸ h ⟨n, hn⟩⟩
  rw [frame_matrix_congr key]
  refine (uniform_probability_equiv (restrict_block_coordinates blo_104) (symplectic_block_estimate blo_104) fun c => ∀ i : I,
      p i (binary_vector_equiv_fin k (c i))).trans ?_
  refine (invariant_under_equiv (Equiv.piCongrRight fun _ : I => binary_vector_equiv_fin k) fun d => ∀ i : I,
      p i (d i)).trans ?_
  exact (uniform_probability_forall fun (i : I) (d : Fin (2 ^ k)) => p i d).trans
    (Finset.prod_coe_sort I fun n => thi_100 fun d : Fin (2 ^ k) => p n d)

private theorem ceil_partition_bounds {q m c d : ℕ} (hm : 0 < m) (hq : 0 < q) :
    q * d / m = c ↔ ⌈(c / q : ℝ) * m⌉₊ ≤ d ∧ d < ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (c : ℝ) * m ≤ d * q ↔ c * m ≤ q * d := by
    norm_cast
    rw [mul_comm d]
  have e2 : (d : ℝ) * q < ((c + 1 : ℕ) : ℝ) * m ↔ q * d < (c + 1) * m := by
    norm_cast
    rw [mul_comm d]
  rw [Nat.ceil_le, Nat.lt_ceil, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq',
      lt_div_iff₀ hq', e1, e2,
    ← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
  generalize q * d / m = x
  omega

theorem uniform_probability_floor_eq {q m c : ℕ} (hm : 0 < m) (hc : c < q) : thi_100 (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : 0 < q := by omega
  have hB : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m :=
      Nat.ceil_le.2 <| mul_le_of_le_one_left (Nat.cast_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast hc) (Nat.cast_nonneg _))
  have hAB : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ :=
      Nat.ceil_mono (by gcongr; exact_mod_cast c.le_succ)
  have hcard : #(univ.filter fun d : Fin m => q * (d : ℕ) / m = c) =
      ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ - ⌈(c / q : ℝ) * m⌉₊ := by
    rw [card_filter_fin_eq_range m fun d => q * d / m = c, ← Nat.card_Ico]
    congr 1
    ext d
    simp only [mem_filter, mem_range, mem_Ico, ceil_partition_bounds hm hq]
    omega
  rw [field_realization_eq_coordinates, hcard, Fintype.card_fin, Nat.cast_sub hAB, sub_div]

theorem tendsto_dyadic_probability {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => thi_100 fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have key := ((tendsto_nat_ceil_mul_div_atTop (a := ((c + 1 : ℕ) / q : ℝ))
      (by positivity)).comp h2).sub
    ((tendsto_nat_ceil_mul_div_atTop (a := (c / q : ℝ)) (by positivity)).comp h2)
  have e : ((c + 1 : ℕ) / q : ℝ) - c / q = 1 / q := by
    push_cast
    ring
  rw [e] at key
  refine key.congr fun k => ?_
  simp [uniform_probability_floor_eq (by positivity : 0 < 2 ^ k) hc]

theorem tendsto_inverse_card (I : Finset prime_measure_index) (h_loc_16306 : local_residue_space prime_measure_index) :
    Tendsto (fun k => finite_event_weight (prime_measure_index.lie_100 k I) fun ω => exists_integral_tuple_of_valuation_bound I (prime_measure_index.approx k ω) h_loc_16306) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))))) := by
  have h : ∀ k, finite_event_weight (prime_measure_index.lie_100 k I) (fun ω => exists_integral_tuple_of_valuation_bound I (prime_measure_index.approx k ω) h_loc_16306) =
      ∏ n ∈ I, thi_100 fun d : Fin (2 ^ k) => SizedAtLeastTwo.size n * (d : ℕ) / 2 ^ k = h_loc_16306 n := fun k =>
    (frame_matrix_congr fun a => by simp only [coefficient_order_condition.invariant_pair_approximation_iff, Fin.ext_iff, prime_measure_index.approx]).trans
      (prod_indicator_pair subset_rfl fun n d => SizedAtLeastTwo.size n * d / 2 ^ k = h_loc_16306 n)
  have hc : (1 / Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) : ℝ) =
      ∏ n ∈ I, 1 / (SizedAtLeastTwo.size n : ℝ) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    rw [Finset.prod_coe_sort I fun n => (SizedAtLeastTwo.size n : ℝ)]
  rw [hc]
  exact (tendsto_finsetProd I fun n _ => tendsto_dyadic_probability (h_loc_16306 n).isLt).congr fun k => (h k).symm

theorem dyadic_prefix_succ (k : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) (n : prime_measure_index) :
    prime_measure_index.inp_100 (k + 1) ω n = 2 * prime_measure_index.inp_100 k ω n + ω (n.evaluate_linear_data k) := by
  simp only [prime_measure_index.inp_100, Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero,
    mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show k - j = k - 1 - j + 1 by have := Finset.mem_range.1 hj; omega, pow_succ]
  ring

theorem dyadic_prefix_extension_lt (k i : ℕ) (ω : local_residue_space indexed_three_by_three_matrix) (n : prime_measure_index) : prime_measure_index.inp_100 k ω n * 2 ^ i ≤
    prime_measure_index.inp_100 (k + i) ω n ∧
    prime_measure_index.inp_100 (k + i) ω n < (prime_measure_index.inp_100 k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, dyadic_prefix_succ, pow_succ]
    have hb : (ω (n.evaluate_linear_data (k + i)) : ℕ) < 2 := (ω _).isLt
    constructor <;> nlinarith [ih.1, ih.2]

theorem card_changes_le_final_value {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hm := hf (Nat.le_add_right m 1)
    split_ifs with h
    · have := lt_of_le_of_ne hm h
      exact (Finset.card_insert_le _ _).trans (by omega)
    · exact ih.trans hm

theorem probability_approx_ne_le (hk : k ≤ k') {n : prime_measure_index} (blo_104 : prime_measure_index.lie_100 k {n} ⊆ J) :
    finite_event_weight J (fun ω => prime_measure_index.approx k ω n ≠ prime_measure_index.approx k' ω n) ≤ SizedAtLeastTwo.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf : Monotone fun d => SizedAtLeastTwo.size n * d / 2 ^ k :=
    fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have key : ∀ ω : local_residue_space indexed_three_by_three_matrix, prime_measure_index.approx k ω n ≠ prime_measure_index.approx (k + i) ω n →
      SizedAtLeastTwo.size n * prime_measure_index.inp_100 k ω n / 2 ^ k ≠
          SizedAtLeastTwo.size n * (prime_measure_index.inp_100 k ω n + 1) / 2 ^ k := by
    intro ω eva_108 heq
    obtain ⟨h1, h2⟩ := dyadic_prefix_extension_lt k i ω n
    refine eva_108 (Fin.ext (le_antisymm ?_ ?_))
    all_goals
      simp only [prime_measure_index.approx]
      rw [show 2 ^ (k + i) = 2 ^ i * 2 ^ k by rw [pow_add, mul_comm], ← Nat.div_div_eq_div_mul]
    · refine Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h1
    · refine (Nat.div_le_div_right (Nat.div_le_of_le_mul ?_)).trans heq.ge
      have := Nat.mul_le_mul_left (SizedAtLeastTwo.size n) h2.le
      linarith
  calc finite_event_weight J (fun ω => prime_measure_index.approx k ω n ≠ prime_measure_index.approx (k + i) ω n)
      ≤ finite_event_weight J (fun ω => ∀ m ∈ ({n} : Finset prime_measure_index), SizedAtLeastTwo.size n * prime_measure_index.inp_100 k ω m / 2 ^ k ≠
          SizedAtLeastTwo.size n * (prime_measure_index.inp_100 k ω m + 1) / 2 ^ k) :=
        event_functional_mono fun a h => by simpa only [Finset.mem_singleton, forall_eq] using key _ h
    _ = thi_100 fun d : Fin (2 ^ k) => SizedAtLeastTwo.size n * (d : ℕ) / 2 ^ k ≠
        SizedAtLeastTwo.size n * (d + 1) / 2 ^ k :=
        (prod_indicator_pair blo_104 fun _ d => SizedAtLeastTwo.size n * d / 2 ^ k ≠
            SizedAtLeastTwo.size n * (d + 1) / 2 ^ k).trans
          (Finset.prod_singleton _ _)
    _ ≤ SizedAtLeastTwo.size n / 2 ^ k := by
        rw [field_realization_eq_coordinates, card_filter_fin_eq_range (2 ^ k) fun d => SizedAtLeastTwo.size n * d / 2 ^ k ≠
            SizedAtLeastTwo.size n * (d + 1) / 2 ^ k,
          Fintype.card_fin]
        have h := card_changes_le_final_value hf (2 ^ k)
        rw [Nat.mul_div_cancel _ (by positivity)] at h
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem approximation_error_le_card_div_pow (hk : k ≤ k') (blo_104 : prime_measure_index.lie_100 k I ⊆ J) :
    finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (prime_measure_index.approx k ω) (prime_measure_index.approx k' ω)) ≤
        (∑ n ∈ I, SizedAtLeastTwo.size n : ℝ) / 2 ^ k := by
  calc finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (prime_measure_index.approx k ω) (prime_measure_index.approx k' ω))
      ≤ ∑ n ∈ I, finite_event_weight J fun ω => prime_measure_index.approx k ω n ≠ prime_measure_index.approx k' ω n := by
        refine (event_functional_mono fun a h => ?_).trans
          (finite_union_le_sum I fun n a => prime_measure_index.approx k (exists_countable_compatible_extension J a) n ≠ prime_measure_index.approx k' (exists_countable_compatible_extension J a) n)
        simpa [coefficient_order_condition.invariant_pair_approximation_iff] using h
    _ ≤ ∑ n ∈ I, (SizedAtLeastTwo.size n : ℝ) / 2 ^ k := Finset.sum_le_sum fun n hn =>
        probability_approx_ne_le hk ((lie_word_functional_mono_1 le_rfl (Finset.singleton_subset_iff.2 hn)).trans blo_104)
    _ = _ := by simp [Finset.sum_div]

end FiniteIntegration
end Ari_102
