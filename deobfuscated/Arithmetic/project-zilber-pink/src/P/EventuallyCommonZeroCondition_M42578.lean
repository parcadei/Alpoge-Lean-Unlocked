module
public import P.PolynomialPairIndexOneX_M45975

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace com_125.polynomial_map_family_condition
open Ari_102 Ari_102.PrimeLocalAnalysis Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def push (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℝ≥0 :=
  ∑ i, if x i = v then w i else 0

def projective_coordinate_set (x : ι → OnePoint (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image x

def eventually_common_zero_condition (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : ℝ :=
  (projective_weight_sum_2 (projective_coordinate_set x) (push w x) : ℝ) ^ 2 - (max (projective_subset_weight (projective_coordinate_set x) (push w x)) 0) ^ 2

def weighted_projective_map (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  weighted_point_map Finset.univ fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0

def CoprimeTripleSequence (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : Prop :=
  ((Finset.univ.filter fun v => weighted_projective_map w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
    weighted_projective_map w x i (x i) = x i

variable (w : ι → ℝ≥0)

theorem common_zero_bound_nonneg (x : ι → OnePoint (ZMod p)) : 0 ≤ eventually_common_zero_condition w x := by
  unfold eventually_common_zero_condition
  have h1 := positive_weight_le_sum (projective_coordinate_set x) (push w x)
  have h0 : (0 : ℝ) ≤ max (projective_subset_weight (projective_coordinate_set x) (push w x)) 0 := le_max_right _ _
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg h0 h0)]

theorem excluded_coordinate_update (x : ι → OnePoint (ZMod p)) (i : ι) (v : OnePoint (ZMod p)) :
    weighted_projective_map w (Function.update x i v) i = weighted_projective_map w x i := by
  unfold weighted_projective_map
  congr 1
  funext u
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · rw [Function.update_of_ne hj]

theorem sum_push_filter (x : ι → OnePoint (ZMod p)) (P : OnePoint (ZMod p) → Prop) :
    ∑ v ∈ projective_coordinate_set x with P v, (push w x v : ℝ) = ∑ i, if P (x i) then (w i : ℝ) else 0 := by
  simp only [push, NNReal.coe_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : x i ∈ projective_coordinate_set x := Finset.mem_image_of_mem x (Finset.mem_univ i)
  by_cases hP : P (x i)
  · rw [Finset.sum_eq_single (x i)]
    · simp [hP]
    · intro v _ wed_100
      simp [Ne.symm wed_100]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hx, hP⟩) h
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun v wed_100 => ?_
    have hv' := (Finset.mem_filter.1 wed_100).2
    have : x i ≠ v := fun h => hP (h ▸ hv')
    simp [this]

theorem sum_fibers_comm (x : ι → OnePoint (ZMod p)) : ∑ v ∈ projective_coordinate_set x, (push w x v : ℝ) = ∑ i, (w i : ℝ) := by
  have h := sum_push_filter w x fun _ => True
  simpa using h

theorem indicator_push_eq_self (x : ι → OnePoint (ZMod p)) :
    (fun v => if v ∈ projective_coordinate_set x then push w x v else 0) = push w x := by
  funext v
  by_cases wed_100 : v ∈ projective_coordinate_set x
  · simp [wed_100]
  · rw [if_neg wed_100]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x i ≠ v := fun h => wed_100 (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    simp [this]

theorem sum_abs_push_erase (x : ι → OnePoint (ZMod p)) (i : ι) :
    ∑ v, |(push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ)| = w i := by
  have hd : ∀ v, (push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ) =
      if x i = v then (w i : ℝ) else 0 := by
    intro v
    simp only [push, NNReal.coe_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · by_cases h : x i = v <;> simp [h]
    · intro j _ hj
      by_cases h : x j = v <;> simp [h, hj]
    · simp
  simp_rw [hd]
  have ha : ∀ v, |(if x i = v then (w i : ℝ) else 0)| = if x i = v then (w i : ℝ) else 0 := by
    intro v
    split_ifs <;> simp
  simp_rw [ha]
  simp

theorem push_collision_bound {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (h_mem_2487 : ∑ i, (w i : ℝ) ≤ 2 * p) (x : ι → OnePoint (ZMod p)) :
    eventually_common_zero_condition w x ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
      2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if CoprimeTripleSequence w x i then 1 else 0) := by
  have prime_bound_le : (0 : ℝ) ≤ projective_weight_sum_2 (projective_coordinate_set x) (push w x) := NNReal.coe_nonneg _
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / p := by positivity
  have hmax := positive_weight_le_sum (projective_coordinate_set x) (push w x)
  have h_ne_zero_348 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) * (if CoprimeTripleSequence w x i then 1 else 0) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h_loc_15115 : 0 ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if CoprimeTripleSequence w x i then 1 else 0) := by positivity
  have h_loc_16384 : eventually_common_zero_condition w x ≤ (projective_weight_sum_2 (projective_coordinate_set x) (push w x) : ℝ) ^ 2 := by
    unfold eventually_common_zero_condition
    nlinarith [sq_nonneg (max (projective_subset_weight (projective_coordinate_set x) (push w x)) 0)]
  by_cases hA : (projective_weight_sum_2 (projective_coordinate_set x) (push w x) : ℝ) ≤ max a ((Fintype.card ι : ℝ) / p) ∨
      (projective_weight_sum_2 (projective_coordinate_set x) (push w x) : ℝ) ≤ projective_subset_weight (projective_coordinate_set x) (push w x)
  · rcases hA with hA | hA
    · have hsq : (projective_weight_sum_2 (projective_coordinate_set x) (push w x) : ℝ) ^ 2 ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 := by
        rcases le_total a ((Fintype.card ι : ℝ) / p) with h | h
        · rw [max_eq_right h] at hA
          nlinarith [mul_le_mul hA hA prime_bound_le matrix_comparison_of_local_data, sq_nonneg a]
        · rw [max_eq_left h] at hA
          nlinarith [mul_le_mul hA hA prime_bound_le (le_trans prime_bound_le hA), sq_nonneg ((Fintype.card ι : ℝ) / p)]
      linarith
    · have h0 : eventually_common_zero_condition w x = 0 := by
        unfold eventually_common_zero_condition
        have : max (projective_subset_weight (projective_coordinate_set x) (push w x)) 0 = projective_weight_sum_2 (projective_coordinate_set x) (push w x) :=
          le_antisymm hmax (le_max_of_le_left hA)
        rw [this]
        ring
      rw [h0]
      nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]
  push_neg at hA
  obtain ⟨hA1, hA2⟩ := hA
  set N := projective_coordinate_set x with hN
  set ω := push w x with hω
  have h_le_8780 : ∑ v ∈ N, (ω v : ℝ) = ∑ i, (w i : ℝ) := sum_fibers_comm w x
  have h_loc_18014 : (N.card : ℝ) ≤ Fintype.card ι := by
    have : N.card ≤ Fintype.card ι := (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
    exact_mod_cast this
  have h_loc_15609 : (projective_weight_sum_2 N ω : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := projective_weight_sum_le_sum_1 N ω
    rw [← h_le_8780]
    exact_mod_cast h
  have h_lt_942 : 0 < a := by
    by_contra h
    push_neg at h
    have hw0 : ∑ i, (w i : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun i _ => (ha i).trans h
    have : (Fintype.card ι : ℝ) / p < projective_weight_sum_2 N ω := lt_of_le_of_lt (le_max_right _ _) hA1
    linarith
  have hfix := card_weighted_fixed_points_le N ω (by rw [h_le_8780]; exact h_mem_2487) h_lt_942 (by
    refine max_lt (lt_of_le_of_lt (le_max_left _ _) hA1) (max_lt ?_ hA2)
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (le_max_right _ _) hA1)
    exact div_le_div_of_nonneg_right h_loc_18014 (Nat.cast_nonneg _))
  have h_loc_23290 : ∑ i, (w i : ℝ) ≤ Fintype.card ι * a := by
    calc ∑ i, (w i : ℝ) ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => ha i
      _ = Fintype.card ι * a := by simp [Finset.sum_const, Finset.card_univ]
  have h_loc_19603 : ((Finset.univ.filter fun v => weighted_point_map N ω v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 := by
    refine hfix.trans ?_
    have : (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * a) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity), h_le_8780]
      calc (∑ i, (w i : ℝ)) * N.card ≤ (Fintype.card ι * a) * Fintype.card ι :=
            mul_le_mul h_loc_23290 h_loc_18014 (Nat.cast_nonneg _) (by positivity)
        _ = (Fintype.card ι : ℝ) ^ 2 / 2 * (2 * a) := by ring
    linarith
  have h_loc_21976 : (0 : ℝ) < projective_weight_sum_2 N ω := lt_of_lt_of_le h_lt_942 (le_max_left _ _) |>.trans hA1
  have h_lt_109 : 0 < projective_weight_sum_2 N ω := by exact_mod_cast h_loc_21976
  have hU := weighted_point_map_extend_zero N ω
  rw [hN, hω, indicator_push_eq_self w x, ← hN, ← hω] at hU
  obtain ⟨pairwise_disjoint_1, hUp⟩ := hU
  have h_loc_7638 := hUp h_lt_109
  have hoff : ∀ i, weighted_projective_map w x i = weighted_point_map N ω := by
    intro i
    have hsum := sum_abs_push_erase w x i
    have hlip := abs_weight_sum_sub_le Finset.univ ω (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)
    rw [hsum, pairwise_disjoint_1] at hlip
    have hwa : (w i : ℝ) < projective_weight_sum_2 N ω := lt_of_le_of_lt (ha i) (lt_of_le_of_lt (le_max_left _ _) hA1)
    have h_loc_8760 : (0 : ℝ) < projective_weight_sum_2 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      have := (abs_le.1 hlip).2
      linarith
    by_contra eva_108
    have hne' : weighted_point_map Finset.univ ω ≠ weighted_point_map Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      rw [h_loc_7638]
      exact fun h => eva_108 h.symm
    rcases weight_sum_bound_of_distinct_points Finset.univ ω _ hne' with h | h
    · rw [pairwise_disjoint_1] at h
      have h2 : (0 : ℝ≥0) < min (projective_weight_sum_2 N ω)
          (projective_weight_sum_2 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)) :=
        lt_min h_lt_109 (by exact_mod_cast h_loc_8760)
      rw [h] at h2
      exact lt_irrefl _ h2
    · rw [hsum, pairwise_disjoint_1] at h
      linarith
  have h_loc_12236 := sum_weight_le_twice_fixed N ω h_lt_109
  rw [h_le_8780, hN, hω, sum_push_filter w x (fun v => weighted_point_map (projective_coordinate_set x) (push w x) v = v), ← hN, ← hω] at h_loc_12236
  have h_loc_9509 : ∑ i, (if weighted_point_map N ω (x i) = x i then (w i : ℝ) else 0) ≤
      ∑ i, (w i : ℝ) * (if CoprimeTripleSequence w x i then 1 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : weighted_point_map N ω (x i) = x i
    · have hb : CoprimeTripleSequence w x i := ⟨by rw [hoff i]; exact h_loc_19603, by rw [hoff i]; exact h⟩
      simp [h, hb]
    · rw [if_neg h]
      exact mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h2 : ∑ i, (w i : ℝ) ≤ 2 * ∑ i, (w i : ℝ) * (if CoprimeTripleSequence w x i then 1 else 0) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 h_ne_zero_348
  calc eventually_common_zero_condition w x ≤ (projective_weight_sum_2 N ω : ℝ) ^ 2 := h_loc_16384
    _ ≤ (∑ i, (w i : ℝ)) ^ 2 := pow_le_pow_left₀ prime_bound_le h_loc_15609 2
    _ ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if CoprimeTripleSequence w x i then 1 else 0) := by nlinarith [h3]
    _ ≤ _ := by nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

omit [Fact p.Prime] in
theorem prod_update_factor (i : ι) (t : ∀ j, T j) (s : T i) :
    ∏ j, (π j (Function.update t i s j) : ℝ) = (π i s : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fact p.Prime] in
theorem sum_product_update_eq_sum (i : ι) (G : (∀ j, T j) → ℝ) :
    ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) =
      ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
  let e : (∀ j, T j) × T i ≃ (∀ j, T j) × T i :=
    { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
      invFun := fun q => (Function.update q.1 i q.2, q.1 i)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hP : ∀ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = (π i (t i) : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
    intro t
    have h := prod_update_factor π i t (t i)
    rwa [Function.update_eq_self] at h
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← e.sum_comp]
  refine Fintype.sum_congr _ _ fun q => ?_
  obtain ⟨t, s⟩ := q
  simp only [e, Equiv.coe_fn_mk, Function.update_idem, Function.update_eq_self, Function.update_self]
  rw [prod_update_factor π i t s, hP t]
  ring

omit [Fact p.Prime] in
theorem sum_prod_weights_eq_one (hπ : ∀ i, ∑ t, π i t = 1) : ∑ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = 1 := by
  rw [← Fintype.prod_sum (fun j (s : T j) => (π j s : ℝ))]
  refine Finset.prod_eq_one fun i _ => ?_
  exact_mod_cast hπ i

theorem coprime_event_weight_le (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    (i : ι) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (if CoprimeTripleSequence w (fun j => cls j (t j)) i then 1 else 0) ≤
      ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
  have h_lt_505 : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun t _ => by split_ifs <;> simp) (hρ i OnePoint.infty)
  have hπi : ∑ s, (π i s : ℝ) = 1 := by exact_mod_cast hπ i
  set G : (∀ j, T j) → ℝ := fun t => if CoprimeTripleSequence w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hinner : ∀ t : ∀ j, T j, ∑ s, (π i s : ℝ) * G (Function.update t i s) ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
    intro t
    set x : ι → OnePoint (ZMod p) := fun j => cls j (t j) with hx
    have h_loc_12675 : ∀ s, (fun j => cls j (Function.update t i s j)) = Function.update x i (cls i s) := by
      intro s
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hx]
    have h_le_3485 : ∀ s, G (Function.update t i s) =
        if ((Finset.univ.filter fun v => weighted_projective_map w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
          weighted_projective_map w x i (cls i s) = cls i s then 1 else 0 := by
      intro s
      simp only [hG, h_loc_12675 s, CoprimeTripleSequence, excluded_coordinate_update, Function.update_self]
    simp_rw [h_le_3485]
    by_cases hC : ((Finset.univ.filter fun v => weighted_projective_map w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1
    · have h1 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => weighted_projective_map w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ weighted_projective_map w x i (cls i s) = cls i s then 1 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v => weighted_projective_map w x i v = v), if cls i s = v then (π i s : ℝ) else 0 := by
        intro s
        rw [Finset.sum_ite_eq]
        simp [hC]
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ v ∈ Finset.univ.filter (fun v => weighted_projective_map w x i v = v), ∑ s, (if cls i s = v then (π i s : ℝ) else 0)
          ≤ ∑ _v ∈ Finset.univ.filter (fun v => weighted_projective_map w x i v = v), ρ := Finset.sum_le_sum fun v _ => hρ i v
        _ = ((Finset.univ.filter fun v => weighted_projective_map w x i v = v).card : ℝ) * ρ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) * ρ := mul_le_mul_of_nonneg_right hC h_lt_505
        _ = _ := by ring
    · have h0 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => weighted_projective_map w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ weighted_projective_map w x i (cls i s) = cls i s then 1 else 0) = 0 := by
        intro s
        simp [hC]
      simp_rw [h0]
      simp only [Finset.sum_const_zero]
      positivity
  calc ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * G t
      = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hπi]
        ring
    _ = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) :=
        (sum_product_update_eq_sum π i G).symm
    _ = ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * ∑ s, (π i s : ℝ) * G (Function.update t i s) := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ ≤ ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hinner t) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ = ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
        rw [← Finset.sum_mul, sum_prod_weights_eq_one π hπ, one_mul]

theorem weighted_product_sum_bound (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (h_mem_2487 : ∑ i, (w i : ℝ) ≤ 2 * p) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * eventually_common_zero_condition w (fun j => cls j (t j)) ≤
      a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2 := by
  set A : ℝ := a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 with hA
  set Ω : ℝ := ∑ i, (w i : ℝ) with h_arg_14319
  set P : (∀ j, T j) → ℝ := fun t => ∏ j, (π j (t j) : ℝ) with hP
  set G : ι → (∀ j, T j) → ℝ := fun i t => if CoprimeTripleSequence w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _
  have h_ne_zero_348 : 0 ≤ Ω := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have h_loc_17797 : ∑ t, P t = 1 := sum_prod_weights_eq_one π hπ
  have h_loc_9509 : ∀ i, ∑ t, P t * G i t ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := fun i => coprime_event_weight_le w cls π hπ hρ i
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ t, eventually_common_zero_condition w (fun j => cls j (t j)) ≤ A + 2 * Ω * ∑ i, (w i : ℝ) * G i t :=
    fun t => push_collision_bound w ha h_mem_2487 _
  have e1 : ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) = 2 * Ω * ∑ i, (w i : ℝ) * ∑ t, P t * G i t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have e2 : ∑ i, (w i : ℝ) * ∑ t, P t * G i t ≤ ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h_loc_9509 i) (NNReal.coe_nonneg _)
  have spe_100 : ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) =
      Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) := by
    rw [← Finset.sum_mul]
  calc ∑ t, P t * eventually_common_zero_condition w (fun j => cls j (t j))
      ≤ ∑ t, P t * (A + 2 * Ω * ∑ i, (w i : ℝ) * G i t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (exists_ad_nilpotent_eigenvector_of_row_pairings t) (hP0 t)
    _ = ∑ t, (A * P t + P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t)) :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = A * ∑ t, P t + ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ A * 1 + 2 * Ω * (Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1))) := by
        rw [h_loc_17797, e1, ← spe_100]
        have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * Ω)
        linarith
    _ = A + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * Ω ^ 2 := by ring

end com_125.polynomial_map_family_condition
