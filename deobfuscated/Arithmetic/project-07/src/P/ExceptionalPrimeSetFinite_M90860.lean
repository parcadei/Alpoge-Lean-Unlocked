module

public import P.SiegelGeneratorOfLift_M61182

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound

open NumberField Height IsDedekindDomain Real Module w_arith.IntegralWeierstrassModels_2

namespace siegel_generator_of_lift

variable {L : Type} [Field L] [NumberField L]

theorem prime_power_weight_nonneg (S : Set (HeightOneSpectrum (𝓞 L))) : 0 ≤ prime_power_weight_bound S :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem prime_power_weight_union_le {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    prime_power_weight_bound (S₁ ∪ S₂) ≤ prime_power_weight_bound S₁ + prime_power_weight_bound S₂ := by
  have h := finsum_mem_union_inter (f := log_residue_norm) h₁ h₂
  have h0 := prime_power_weight_nonneg (S₁ ∩ S₂)
  unfold prime_power_weight_bound at *
  linarith

theorem prime_power_weight_bound_mono {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₂ : S₂.Finite) (h : S₁ ⊆ S₂) :
    prime_power_weight_bound S₁ ≤ prime_power_weight_bound S₂ := by
  have hu := finsum_mem_union (f := log_residue_norm) (Set.disjoint_sdiff_right : Disjoint S₁ (S₂ \ S₁))
    (h₂.subset h) (h₂.subset Set.sdiff_subset)
  rw [Set.union_sdiff_cancel h] at hu
  have h0 := prime_power_weight_nonneg (S₂ \ S₁)
  unfold prime_power_weight_bound at *
  linarith

theorem prime_weight_biunion_le {ι : Type} (s : Finset ι) (P : ι → Set (HeightOneSpectrum (𝓞 L)))
    (hP : ∀ i ∈ s, (P i).Finite) : prime_power_weight_bound (⋃ i ∈ s, P i) ≤ ∑ i ∈ s, prime_power_weight_bound (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prime_power_weight_bound]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, (P i).Finite := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hU : (⋃ i ∈ s, P i).Finite := s.finite_toSet.biUnion hs
    have h := prime_power_weight_union_le (hP a (Finset.mem_insert_self a s)) hU
    linarith [ih hs]

theorem exceptional_prime_set_finite (hF : finite_support_finite_place_order) {k : ℕ} (ρ : Fin (k + 1) → L) {x : L}
    (hx : specialized_monomial_linear_map ρ x ≠ 0) : (exceptional_prime_set_1 ρ x).Finite := by
  have h : exceptional_prime_set_1 ρ x = ⋃ a, {v | finite_place_order v (x - integral_family_over_fraction_field ρ a) ≠ 0} := by
    ext v
    simp [exceptional_prime_set_1]
  rw [h]
  exact Set.finite_iUnion fun a => hF L _ (Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a))

theorem coordinate_prime_support_finite (hF : finite_support_finite_place_order) {k : ℕ} (ρ : Fin (k + 1) → L) (hρ : field_tuple_condition ρ) :
    (coordinate_prime_support ρ).Finite := by
  have h : coordinate_prime_support ρ ⊆ ⋃ a, ⋃ b, {v | a ≠ b ∧ finite_place_order v (integral_family_over_fraction_field ρ a - integral_family_over_fraction_field ρ b) ≠ 0} := by
    rintro v ⟨a, b, hab, wed_100⟩
    exact Set.mem_iUnion₂.mpr ⟨a, b, hab, wed_100⟩
  refine Set.Finite.subset (Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_) h
  by_cases hab : a = b
  · simp [hab]
  · exact (hF L _ (sub_ne_zero.mpr (hρ.2.ne hab))).subset fun v wed_100 => wed_100.2

theorem exceptional_prime_weight_le (hF : finite_support_finite_place_order) {k n : ℕ} (ρ : Fin (k + 1) → L) (hρ : field_tuple_condition ρ)
    {x₀ : L} (hx₀ : specialized_monomial_linear_map ρ x₀ ≠ 0) (x : Fin n → L) (hx : ∀ i, specialized_monomial_linear_map ρ (x i) ≠ 0) :
    prime_power_weight_bound (coordinate_prime_support ρ ∪ ⋃ i, exceptional_prime_set_1 ρ (x i)) ≤ prime_power_weight_bound (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀) +
      ∑ i, prime_power_weight_bound (exceptional_prime_set_1 ρ (x i) \ (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀)) := by
  set S := coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀
  have hS : S.Finite := (coordinate_prime_support_finite hF ρ hρ).union (exceptional_prime_set_finite hF ρ hx₀)
  have hP : ∀ i ∈ (Finset.univ : Finset (Fin n)), (exceptional_prime_set_1 ρ (x i) \ S).Finite :=
    fun i _ => (exceptional_prime_set_finite hF ρ (hx i)).subset Set.sdiff_subset
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin n)), exceptional_prime_set_1 ρ (x i) \ S).Finite :=
    Finset.univ.finite_toSet.biUnion hP
  have hsub : coordinate_prime_support ρ ∪ ⋃ i, exceptional_prime_set_1 ρ (x i) ⊆
      S ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), exceptional_prime_set_1 ρ (x i) \ S := by
    rintro v (wed_100 | wed_100)
    · exact Or.inl (Or.inl wed_100)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp wed_100
      by_cases hs : v ∈ S
      · exact Or.inl hs
      · exact Or.inr (Set.mem_biUnion (x := i) (by simp) ⟨hi, hs⟩)
  have h1 := prime_power_weight_bound_mono (hS.union hU) hsub
  have h2 := prime_power_weight_union_le hS hU
  have h3 := prime_weight_biunion_le Finset.univ _ hP
  linarith

theorem sum_log_height_specialization {k n : ℕ} (ρ : Fin (k + 1) → L) (x : Fin n → L) :
    ∑ j, logHeight₁ (mem_and_valuation_lt_one_of_specialization ρ x j) = ∑ j, logHeight₁ (ρ j) + ∑ i, logHeight₁ (x i) := by
  have h : k + 1 + n = k + n + 1 := by omega
  rw [← Fintype.sum_equiv (finCongr h) (fun j => logHeight₁ (mem_and_valuation_lt_one_of_specialization ρ x (finCongr h j))) _ (fun _ => rfl),
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    simp [mem_and_valuation_lt_one_of_specialization, hj]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ¬ k + 1 + (i : ℕ) ≤ k := by omega
    simp [mem_and_valuation_lt_one_of_specialization, hi]


theorem choose_two_le_scaled {N k : ℕ} (h : Hyperbolic_1 N (k + 2)) :
    ((k + 3).choose 2 : ℝ) < ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      ((k + 2).choose 2 : ℝ) ≤ ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      0 < ((k + 2).choose 2 : ℝ) := by
  obtain ⟨-, hμ⟩ := h
  have h1 : k + 2 - 1 = k + 1 := by omega
  rw [h1] at hμ
  have hE : (k + 3).choose 2 * 2 = (k + 3) * (k + 2) := by
    have := Nat.add_one_mul_choose_eq (k + 2) 1
    simp only [Nat.choose_one_right] at this
    linarith
  have hB : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
    have := Nat.add_one_mul_choose_eq (k + 1) 1
    simp only [Nat.choose_one_right] at this
    linarith
  set μ := N / Nat.gcd N (k + 2)
  have hμ1 : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h0 | h0
    · rw [h0] at hμ
      simp at hμ
    · exact h0
  have hlt : (k + 3).choose 2 < μ * (k + 2).choose 2 := by nlinarith
  have hle : (k + 2).choose 2 ≤ μ * (k + 2).choose 2 := Nat.le_mul_of_pos_left _ hμ1
  have hpos : 0 < (k + 2).choose 2 := Nat.choose_pos (by omega)
  exact ⟨by exact_mod_cast hlt, by exact_mod_cast hle, by exact_mod_cast hpos⟩

theorem le_affine_average {n : ℕ} {s α β : ℝ} (f : Fin (n + 1) → ℝ) (h : ∀ i, s ≤ α * f i + β) :
    s ≤ α * ((∑ i, f i) / ((n : ℝ) + 1)) + β := by
  have hs : ∑ _i : Fin (n + 1), s ≤ ∑ i, (α * f i + β) := Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have he : α * ((∑ i, f i) / ((n : ℝ) + 1)) = α * (∑ i, f i) / ((n : ℝ) + 1) := by ring
  rw [he, ← sub_le_iff_le_add, le_div_iff₀ hpos]
  linarith

theorem le_of_normalized_gap {A E B m H l δ : ℝ} (hA : 0 < A) (hBA : B ≤ A) (hl : 0 ≤ l)
    (hδ : δ = (A - E) / A) (h : A * m ≤ E * H + B * l) : m ≤ (1 - δ) * H + l := by
  have he : A * ((1 - δ) * H + l) = E * H + A * l := by
    rw [hδ]
    field_simp
    ring
  have h_loc_5694 := mul_le_mul_of_nonneg_right hBA hl
  exact le_of_mul_le_mul_left (by linarith) hA

theorem combine_height_inequalities {T U s WeightedIrreducibilityBounds J M HomogeneousMonomialCircuit D l e C c κ δ n₁ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ n₁ * δ) (hn₁ : 1 ≤ n₁) (hT : 0 ≤ T) (hl : 0 ≤ l)
    (h₁ : T ≤ U + δ / (3 * (3 * k + 4)) * J + D + e * C) (h₂ : U ≤ s + WeightedIrreducibilityBounds)
    (h₃ : WeightedIrreducibilityBounds ≤ (1 - δ) * T + n₁ * l) (h₄ : s ≤ |c| * (T / n₁) + |c| * e) (h₅ : J ≤ M + HomogeneousMonomialCircuit)
    (h₆ : M ≤ 3 * (k + 1) * (T / n₁) + 3 * (k + 1) * l) (h₇ : HomogeneousMonomialCircuit ≤ T + n₁ * l)
    (h₈ : D ≤ |κ| * (3 * k + 4) * (T / n₁) + |κ| * ((3 * k + 4) * l + e)) :
    T ≤ 3 / δ * (|c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C) := by
  have hn₀ : (0 : ℝ) < n₁ := by linarith
  have ha : n₁ * (T / n₁) = T := by field_simp
  have ha0 : 0 ≤ T / n₁ := div_nonneg hT hn₀.le
  have h_loc_10277 : T / n₁ ≤ T := div_le_self hT hn₁
  set a := T / n₁
  have hk : (0 : ℝ) < 3 * k + 4 := by positivity
  set ε := δ / (3 * (3 * k + 4)) with h_arg_3884
  have hε : ε * (3 * k + 4) = δ / 3 := by
    rw [h_arg_3884]
    field_simp
  have hε0 : 0 ≤ ε := by positivity
  have val_151 : (0 : ℝ) ≤ 3 * (k + 1) := by positivity
  have blo_104 : J ≤ (3 * k + 4) * (T + n₁ * l) := by
    have h1 : (3 * (k + 1) : ℝ) * l ≤ 3 * (k + 1) * (n₁ * l) :=
      mul_le_mul_of_nonneg_left (by nlinarith) val_151
    have h2 : (3 * (k + 1) : ℝ) * a ≤ 3 * (k + 1) * T := mul_le_mul_of_nonneg_left h_loc_10277 val_151
    linarith
  have h_loc_11264 : ε * J ≤ δ / 3 * (T + n₁ * l) := by
    calc ε * J ≤ ε * ((3 * k + 4) * (T + n₁ * l)) := mul_le_mul_of_nonneg_left blo_104 hε0
      _ = ε * (3 * k + 4) * (T + n₁ * l) := by ring
      _ = δ / 3 * (T + n₁ * l) := by rw [hε]
  have hca : (|c| + |κ| * (3 * k + 4)) * a ≤ δ / 3 * T := by
    have := mul_le_mul_of_nonneg_right hn ha0
    rw [← ha]
    linarith
  have key : δ / 3 * T ≤
      |c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

end siegel_generator_of_lift


open siegel_generator_of_lift in
theorem siegel_generator_from_lift : siegel_generator_of_lift := by
  intro h_loc_23420 h_le_66 h_loc_9028 h_loc_3728 hF N k e κ hN
  obtain ⟨c, hc⟩ := h_loc_9028 k
  obtain ⟨h_loc_3274, hBA, hB0⟩ := choose_two_le_scaled hN
  set A : ℝ := ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ)
  have hA : 0 < A := hB0.trans_le hBA
  obtain ⟨δ, h_arg_13908⟩ : ∃ δ : ℝ, δ = (A - ((k + 3).choose 2 : ℝ)) / A := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [h_arg_13908]
    exact div_pos (by linarith) hA
  set n : ℕ := ⌈3 * (|c| + |κ| * (3 * k + 4)) / δ⌉₊ with h_arg_14238
  have hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ ((n : ℝ) + 1) * δ := by
    have h := Nat.le_ceil (3 * (|c| + |κ| * (3 * k + 4)) / δ)
    rw [← h_arg_14238, div_le_iff₀ hδ] at h
    nlinarith
  refine ⟨n, δ / (3 * (3 * k + 4)), by positivity, fun C => ⟨3 / δ * (|c| * e + ((n : ℝ) + 1) * (e * log 2) +
    δ / 3 * (((n : ℝ) + 1) * (e * log 2)) + |κ| * ((3 * k + 4) * (e * log 2) + e) + e * C) + e * log 2, ?_⟩⟩
  intro L _ _ hL ρ hρ x₀ x hx₀ hx h_loc_3471
  have hfin : (finrank ℚ L : ℝ) = e := by rw [hL]
  have hl : (0 : ℝ) ≤ e * log 2 := by positivity
  set l : ℝ := e * log 2
  set T : ℝ := ∑ i, tuple_local_size ρ (x i) with h_arg_14208
  have h_ne_zero_173 : ∀ i, 0 ≤ tuple_local_size ρ (x i) := fun i => logHeight_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => h_ne_zero_173 i
  have first_period_eq : 0 ≤ projective_tuple_height ρ := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ (ρ j)
  have h_loc_17913 : ∀ i, logHeight₁ (x i) ≤ tuple_local_size ρ (x i) + l ∧
      projective_tuple_height ρ ≤ 3 * (k + 1) * (tuple_local_size ρ (x i) + l) := by
    intro i
    have h := h_loc_23420 L k ρ (x i) hρ (hx i).1
    rw [hfin] at h
    exact h
  have h_loc_14297 : ∀ i, prime_power_weight_bound (exceptional_prime_set_1 ρ (x i) \ (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀)) ≤
      (1 - δ) * tuple_local_size ρ (x i) + l := by
    intro i
    obtain ⟨z, hz⟩ := (hx i).2.1
    have h := h_le_66 L N k ρ (x i) x₀ z hρ (hx i).1 hx₀ hz
    rw [hfin] at h
    exact le_of_normalized_gap hA hBA hl h_arg_13908 h
  have h₃ : ∑ i, prime_power_weight_bound (exceptional_prime_set_1 ρ (x i) \ (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀)) ≤ (1 - δ) * T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, ((1 - δ) * tuple_local_size ρ (x i) + l) := Finset.sum_le_sum fun i _ => h_loc_14297 i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← h_arg_14208]
        simp
  have h₄ : prime_power_weight_bound (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀) ≤ |c| * (T / ((n : ℝ) + 1)) + |c| * e := by
    refine le_affine_average (fun i => tuple_local_size ρ (x i)) fun i => ?_
    have h := hc L ρ (x i) x₀ hρ (hx i).1 hx₀ (hx i).2.2.1
    rw [hfin] at h
    have eva_108 : 0 ≤ tuple_local_size ρ (x i) + e := add_nonneg (h_ne_zero_173 i) (Nat.cast_nonneg e)
    have := mul_le_mul_of_nonneg_right (le_abs_self c) eva_108
    linarith
  have h₈ : log |(discr L : ℝ)| ≤ |κ| * (3 * k + 4) * (T / ((n : ℝ) + 1)) + |κ| * ((3 * k + 4) * l + e) := by
    refine le_affine_average (fun i => tuple_local_size ρ (x i)) fun i => ?_
    have h := (hx i).2.2.2
    obtain ⟨h1, h2⟩ := h_loc_17913 i
    have eva_108 : 0 ≤ logHeight₁ (x i) + projective_tuple_height ρ + e := by positivity
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self κ) eva_108
    have h4 : logHeight₁ (x i) + projective_tuple_height ρ + e ≤ (3 * k + 4) * tuple_local_size ρ (x i) + ((3 * k + 4) * l + e) := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg κ)
    linarith
  have h₆ : projective_tuple_height ρ ≤ 3 * (k + 1) * (T / ((n : ℝ) + 1)) + 3 * (k + 1) * l := by
    refine le_affine_average (fun i => tuple_local_size ρ (x i)) fun i => ?_
    linarith [(h_loc_17913 i).2]
  have h₇ : ∑ i, logHeight₁ (x i) ≤ T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, (tuple_local_size ρ (x i) + l) := Finset.sum_le_sum fun i _ => (h_loc_17913 i).1
      _ = _ := by
        rw [Finset.sum_add_distrib, ← h_arg_14208]
        simp
  have h₅ : logHeight (mem_and_valuation_lt_one_of_specialization ρ x) ≤ projective_tuple_height ρ + ∑ i, logHeight₁ (x i) := by
    have h0 : mem_and_valuation_lt_one_of_specialization ρ x 0 = 1 := by simpa [mem_and_valuation_lt_one_of_specialization] using hρ.1
    have h := h_loc_3728 L (mem_and_valuation_lt_one_of_specialization ρ x) h0
    rw [sum_log_height_specialization] at h
    exact h
  have h₂ := exceptional_prime_weight_le hF ρ hρ hx₀ x fun i => (hx i).1
  have hbound := combine_height_inequalities hδ hn (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hT hl h_loc_3471 h₂ h₃ h₄ h₅ h₆
    h₇ h₈
  have hx0 : tuple_local_size ρ (x 0) ≤ T := Finset.single_le_sum (fun i _ => h_ne_zero_173 i) (Finset.mem_univ 0)
  linarith [(h_loc_17913 0).1]

end w_arith.quadratic_field_conjugate_height_bound
