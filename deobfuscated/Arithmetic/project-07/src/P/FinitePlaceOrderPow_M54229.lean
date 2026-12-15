module
public import P.ExceptionalPrimeWeightBoundOfPowerRati_M52396
public import P.IntermediateFieldPolynomialConditionHo_M50059
public import P.HeightOnePrimeSpec_M53020
public import P.MinOrderLeOfValuationLe_M51851

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound

open NumberField IsDedekindDomain w_arith.IntegralWeierstrassModels_2

private theorem finite_place_order_one_1 {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) :
    finite_place_order v (1 : L) = 0 := by
  simp [finite_place_order]

private theorem finite_place_order_prod {L ι : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))
    (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    finite_place_order v (∏ i ∈ s, f i) = ∑ i ∈ s, finite_place_order v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finite_place_order_one_1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      intermediate_field_polynomial_condition_holds_6 L v _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem finite_place_order_pow_3 {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) {z : L}
    (hz : z ≠ 0) (n : ℕ) : finite_place_order v (z ^ n) = n * finite_place_order v z := by
  induction n with
  | zero => simp [finite_place_order_one_1]
  | succ n ih =>
    rw [pow_succ, intermediate_field_polynomial_condition_holds_6 L v _ _ (pow_ne_zero n hz) hz, ih]
    push_cast
    ring

private theorem sum_triangle_by_degree {k : ℕ} (g : Fin (k + 2) → ℤ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2), (g p.1 + g p.2) =
      ((k : ℤ) + 1) * ∑ a, g a := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsplit : ∀ a b : Fin (k + 2), (if a < b then g a + g b else 0) =
      (if a < b then g a else 0) + (if a < b then g b else 0) := by
    intro a b
    split_ifs <;> simp
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if a < b then g b else 0), ← Finset.sum_add_distrib]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a : Fin (k + 2), ∑ b, ((if a < b then g a else 0) + (if b < a then g a else 0)) =
      ((k : ℤ) + 1) * g a := by
    intro a
    have h1 : ∀ b : Fin (k + 2), (if a < b then g a else 0) + (if b < a then g a else 0) =
        if b ≠ a then g a else 0 := by
      intro b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, ne_of_gt h, not_lt_of_gt h]
      · simp [h]
      · simp [h, ne_of_lt h, not_lt_of_gt h]
    simp only [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, exists_ad_nilpotent_eigenvector_of_row_pairings]

private theorem div_gcd_dvd_of_dvd_mul {N r n : ℕ} (hr : 0 < r) (h : N ∣ r * n) : N / Nat.gcd N r ∣ n := by
  have hg : 0 < Nat.gcd N r := Nat.gcd_pos_of_pos_right N hr
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  refine hcop.dvd_of_dvd_mul_left ?_
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right N r), ← mul_assoc, mul_comm (Nat.gcd N r),
    Nat.div_mul_cancel (Nat.gcd_dvd_left N r), hc]

private theorem choose_two_identities (k : ℕ) :
    2 * ((k + 2).choose 2 : ℤ) = (k + 2) * (k + 1) ∧
      ((k + 3).choose 2 : ℤ) = (k + 2).choose 2 + (k + 2) := by
  have h1 : ∀ n : ℕ, 2 * (n + 1).choose 2 = (n + 1) * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, mul_add, ih]
      ring
  have h2 : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ' (k + 2) 1
  rw [Nat.choose_one_right] at h2
  constructor
  · have := h1 (k + 1)
    have h3 : ((2 * (k + 2).choose 2 : ℕ) : ℤ) = ((k + 2) * (k + 1) : ℕ) := by exact_mod_cast this
    push_cast at h3
    exact h3
  · rw [h2]
    push_cast
    ring

theorem finite_place_property : dedekind_lattice_condition := by
  intro L _ _ N k ρ x x₀ z v hnorm hx hx₀ hz h_loc_9509 h_arg_12915 h_loc_14297 m hm
  have hinj : Function.Injective (integral_family_over_fraction_field ρ) := hnorm.2
  have hd : ∀ a, x - integral_family_over_fraction_field ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a)
  have hd₀ : ∀ a, x₀ - integral_family_over_fraction_field ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
  have h_loc_5640 : ∀ a b, a ≠ b → finite_place_order v (integral_family_over_fraction_field ρ a - integral_family_over_fraction_field ρ b) = 0 := by
    intro a b hab
    by_contra h
    exact h_loc_9509 ⟨a, b, hab, h⟩
  have h_loc_3673 : ∀ a, finite_place_order v (x₀ - integral_family_over_fraction_field ρ a) = 0 := by
    intro a
    by_contra h
    exact h_arg_12915 ⟨a, h⟩
  obtain ⟨a₁, ha₁⟩ := h_loc_14297
  set o : Fin (k + 2) → ℤ := fun a => finite_place_order v (x - integral_family_over_fraction_field ρ a) with ho
  have stable_subspace_of_commuting_span : ∀ a b, a ≠ b → min (o a) (o b) ≤ 0 ∧ (o a ≠ o b → min (o a) (o b) = 0) := by
    intro a b hab
    have hsub : (x - integral_family_over_fraction_field ρ a) - (x - integral_family_over_fraction_field ρ b) = integral_family_over_fraction_field ρ b - integral_family_over_fraction_field ρ a := by ring
    have eva_108 : x - integral_family_over_fraction_field ρ a ≠ x - integral_family_over_fraction_field ρ b := fun h => hab (hinj (by linear_combination -h))
    have h := height_one_prime_bound_3 L v _ _ (hd a) (hd b) eva_108
    rw [hsub, h_loc_5640 b a hab.symm] at h
    exact ⟨h.1, fun h' => (h.2 h').symm⟩
  have h_loc_7251 : ∀ a b, a ≠ b → (x - integral_family_over_fraction_field ρ a)⁻¹ - (x - integral_family_over_fraction_field ρ b)⁻¹ ≠ 0 ∧
      finite_place_order v ((x - integral_family_over_fraction_field ρ a)⁻¹ - (x - integral_family_over_fraction_field ρ b)⁻¹) = -(o a + o b) := by
    intro a b hab
    have hab' : integral_family_over_fraction_field ρ a - integral_family_over_fraction_field ρ b ≠ 0 := sub_ne_zero.mpr (hinj.ne hab)
    have heq : (x - integral_family_over_fraction_field ρ a)⁻¹ - (x - integral_family_over_fraction_field ρ b)⁻¹ =
        (integral_family_over_fraction_field ρ a - integral_family_over_fraction_field ρ b) * ((x - integral_family_over_fraction_field ρ a)⁻¹ * (x - integral_family_over_fraction_field ρ b)⁻¹) := by
      field_simp [hd a, hd b]
      ring
    have hi : (x - integral_family_over_fraction_field ρ a)⁻¹ * (x - integral_family_over_fraction_field ρ b)⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hd a)) (inv_ne_zero (hd b))
    rw [heq]
    refine ⟨mul_ne_zero hab' hi, ?_⟩
    rw [intermediate_field_polynomial_condition_holds_6 L v _ _ hab' hi, intermediate_field_polynomial_condition_holds_6 L v _ _ (inv_ne_zero (hd a)) (inv_ne_zero (hd b)),
      height_one_prime_spec L v, height_one_prime_spec L v, h_loc_5640 a b hab]
    ring
  have hQ : finite_place_order v (tuple_eval_1 ρ x) = -((k + 2 : ℤ) * ∑ a, o a) := by
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin (k + 2))), (x - integral_family_over_fraction_field ρ a)⁻¹ ≠ 0 :=
      fun a _ => inv_ne_zero (hd a)
    have h2 : ∀ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        (x - integral_family_over_fraction_field ρ p.1)⁻¹ - (x - integral_family_over_fraction_field ρ p.2)⁻¹ ≠ 0 :=
      fun p hp => (h_loc_7251 p.1 p.2 (Finset.mem_filter.mp hp).2.ne).1
    have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        finite_place_order v ((x - integral_family_over_fraction_field ρ p.1)⁻¹ - (x - integral_family_over_fraction_field ρ p.2)⁻¹) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2), -(o p.1 + o p.2) :=
      Finset.sum_congr rfl fun p hp => (h_loc_7251 p.1 p.2 (Finset.mem_filter.mp hp).2.ne).2
    unfold tuple_eval_1
    rw [intermediate_field_polynomial_condition_holds_6 L v _ _ (Finset.prod_ne_zero_iff.mpr h1) (Finset.prod_ne_zero_iff.mpr h2),
      finite_place_order_prod v _ _ h1, finite_place_order_prod v _ _ h2, h3]
    simp only [height_one_prime_spec L v, Finset.sum_neg_distrib]
    rw [sum_triangle_by_degree o]
    ring
  have hS : (N : ℤ) ∣ ∑ a, o a := by
    have hf₀ : finite_place_order v (specialized_monomial_linear_map ρ x₀) = 0 := by
      unfold specialized_monomial_linear_map
      rw [finite_place_order_prod v _ _ fun a _ => hd₀ a]
      simp [h_loc_3673]
    have hf : finite_place_order v (specialized_monomial_linear_map ρ x) = ∑ a, o a := by
      unfold specialized_monomial_linear_map
      rw [finite_place_order_prod v _ _ fun a _ => hd a]
    have h_le_7404 : z ^ N ≠ 0 := left_ne_zero_of_mul (hz ▸ hx)
    rw [← hf, ← hz, intermediate_field_polynomial_condition_holds_6 L v _ _ h_le_7404 hx₀, hf₀, add_zero]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp [finite_place_order_one_1]
    · rw [finite_place_order_pow_3 v (fun h => h_le_7404 (by rw [h, zero_pow hN.ne'])) N]
      exact Dvd.intro _ rfl
  obtain ⟨nor_101, hE⟩ := choose_two_identities k
  have hc0 : (0 : ℤ) ≤ ((k + 2).choose 2 : ℕ) := by positivity
  have hm' : ∀ a, m ≤ -o a := fun a => (hm a).trans_eq (height_one_prime_spec L v _)
  rw [hQ, Nat.cast_mul, hE]
  set μ := N / Nat.gcd N (k + 2) with hμ
  set c : ℤ := (((k + 2).choose 2 : ℕ) : ℤ)
  by_cases hneg : ∃ a₂, o a₂ < 0
  ·
    obtain ⟨a₂, ha₂⟩ := hneg
    have szp_100 : ∀ b, o b = o a₂ := by
      intro b
      by_cases hb : b = a₂
      · rw [hb]
      · by_contra eva_108
        have h := (stable_subspace_of_commuting_span b a₂ hb).2 eva_108
        have : min (o b) (o a₂) ≤ o a₂ := min_le_right _ _
        omega
    have hsum : ∑ a, o a = (k + 2) * o a₂ := by
      rw [Finset.sum_congr rfl fun b _ => szp_100 b, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hsum] at hS ⊢
    have hdvd : N ∣ (k + 2) * (o a₂).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hS
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have hμt : μ ≤ (o a₂).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr ha₂.ne) (div_gcd_dvd_of_dvd_mul (by omega) hdvd)
    have h_loc_17532 : (μ : ℤ) ≤ -o a₂ := by omega
    have h1 : (μ : ℤ) * c ≤ -o a₂ * c := mul_le_mul_of_nonneg_right h_loc_17532 hc0
    have h2 : (c + (k + 2)) * m ≤ (c + (k + 2)) * -o a₂ :=
      mul_le_mul_of_nonneg_left (hm' a₂) (by positivity)
    nlinarith
  ·
    push Not at hneg
    have hu : 0 < o a₁ := lt_of_le_of_ne (hneg a₁) (Ne.symm ha₁)
    have h_le_2243 : ∀ b, b ≠ a₁ → o b = 0 := by
      intro b hb
      have h := (stable_subspace_of_commuting_span b a₁ hb).1
      have := hneg b
      omega
    have hsum : ∑ a, o a = o a₁ :=
      Finset.sum_eq_single a₁ (fun b _ hb => h_le_2243 b hb) (fun h => absurd (Finset.mem_univ a₁) h)
    rw [hsum] at hS ⊢
    have h_ne_zero_69 : (μ : ℤ) ≤ o a₁ := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hμ, hN]
        omega
      · have h_le_634 : (N : ℤ) ≤ o a₁ := Int.le_of_dvd hu hS
        have : μ ≤ N := Nat.div_le_self _ _
        omega
    have h1 : (μ : ℤ) * c ≤ o a₁ * c := mul_le_mul_of_nonneg_right h_ne_zero_69 hc0
    have h2 : (c + (k + 2)) * m ≤ (c + (k + 2)) * -o a₁ :=
      mul_le_mul_of_nonneg_left (hm' a₁) (by positivity)
    nlinarith

end w_arith.quadratic_field_conjugate_height_bound
