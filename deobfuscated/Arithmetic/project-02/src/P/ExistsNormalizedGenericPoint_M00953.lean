import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace number_field_abs_value_estimate

variable {K : Type} [Field K] [Algebra base_field K]

theorem place_exponent_zero (P : Place_1 base_field K) : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.valuation_index 0 = 0 := by
    unfold Place_1.valuation_index
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [Place_1.valuation_pow_degree_le_of_total_degree_le, P.R.zero_mem, h0]

variable [IsCurveFunctionField base_field K]

theorem valuation_exponent_one (L : Bou_101) (P : Place_1 base_field K) : P.valuation_pow_degree_le_of_total_degree_le 1 = 0 := by
  have := L.intermediate_field_polynomial_condition_holds_6 base_field K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem place_bound_const_mul (L : Bou_101) {P : Place_1 base_field K} {m n : ℤ} {a c : K} (ha : P.finrank_le_sum_local_contributions m a)
    (hc : P.finrank_le_sum_local_contributions n c) : P.finrank_le_sum_local_contributions (m + n) (a * c) := by
  by_cases a0 : a = 0
  · left; simp [a0]
  by_cases c0 : c = 0
  · left; simp [c0]
  rcases ha with h | h
  · exact absurd h a0
  rcases hc with h' | h'
  · exact absurd h' c0
  right
  rw [L.intermediate_field_polynomial_condition_holds_6 base_field K P a c a0 c0]
  omega

theorem local_condition_zero_of_mem (L : Bou_101) {P : Place_1 base_field K} {a : K} (h : a ∈ P.R) : P.finrank_le_sum_local_contributions 0 a :=
  (L.field_algebra_condition_4 base_field K P a).mp h

theorem mem_ring_of_order_nonneg (L : Bou_101) {P : Place_1 base_field K} {a : K} (h : P.finrank_le_sum_local_contributions 0 a) : a ∈ P.R :=
  (L.field_algebra_condition_4 base_field K P a).mpr h

theorem local_bound_pow (L : Bou_101) {P : Place_1 base_field K} {n : ℤ} {a : K} (ha : P.finrank_le_sum_local_contributions n a) (m : ℕ) :
    P.finrank_le_sum_local_contributions (m * n) (a ^ m) := by
  induction m with
  | zero => right; simp [valuation_exponent_one L P]
  | succ m ih =>
    rw [pow_succ]
    have e : ((m + 1 : ℕ) : ℤ) * n = m * n + n := by push_cast; ring
    rw [e]
    exact place_bound_const_mul L ih ha

theorem local_bound_neg (L : Bou_101) {P : Place_1 base_field K} {n : ℤ} {a : K} (ha : P.finrank_le_sum_local_contributions n a) :
    P.finrank_le_sum_local_contributions n (-a) := by
  have h1 : P.finrank_le_sum_local_contributions 0 (-1 : K) := local_condition_zero_of_mem L (P.R.neg_mem _ P.R.one_mem)
  have := place_bound_const_mul L h1 ha
  rwa [zero_add, neg_one_mul] at this

theorem local_bound_sub (L : Bou_101) {P : Place_1 base_field K} {n : ℤ} {a c : K} (ha : P.finrank_le_sum_local_contributions n a)
    (hc : P.finrank_le_sum_local_contributions n c) : P.finrank_le_sum_local_contributions n (a - c) := by
  rw [sub_eq_add_neg]
  exact L.to_add_valuation_1 base_field K P n a (-c) ha (local_bound_neg L hc)

theorem transfer_of_surjective_reindexing (L : Bou_101) {P : Place_1 base_field K} {a : K} {c : base_field}
    (h : P.finrank_le_sum_local_contributions 1 (a - algebraMap base_field K c)) : P.val a = c := by
  have hex : ∃ c : base_field, P.finrank_le_sum_local_contributions 1 (a - algebraMap base_field K c) := ⟨c, h⟩
  have wed_100 : P.val a = Classical.choose hex := by
    unfold Place_1.val
    rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [wed_100]
  by_contra eva_108
  have hd := local_bound_sub L hs h
  have e : a - algebraMap base_field K (Classical.choose hex) - (a - algebraMap base_field K c) =
      algebraMap base_field K (c - Classical.choose hex) := by
    rw [map_sub]; ring
  rw [e] at hd
  have hne' : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm eva_108)
  rcases hd with h0 | h1
  · exact hne' ((map_eq_zero_iff _ (algebraMap base_field K).injective).mp h0)
  · rw [L.field_algebra_condition base_field K P _ hne'] at h1
    omega

theorem constant_mem_and_eval (L : Bou_101) (P : Place_1 base_field K) (c : base_field) :
    P.val (algebraMap base_field K c) = c :=
  transfer_of_surjective_reindexing L (by left; simp)

theorem residue_congr_mul (L : Bou_101) {P : Place_1 base_field K} {a c : K} (ha : P.finrank_le_sum_local_contributions 0 a) (hc : P.finrank_le_sum_local_contributions 0 c) :
    P.val (a * c) = P.val a * P.val c := by
  apply transfer_of_surjective_reindexing L
  have h1 := L.field_extension_condition_31 base_field K P a ha
  have h2 := L.field_extension_condition_31 base_field K P c hc
  have hk : P.finrank_le_sum_local_contributions 0 (algebraMap base_field K (P.val a)) := local_condition_zero_of_mem L (P.coefficient_map_eq _)
  have e : a * c - algebraMap base_field K (P.val a * P.val c) =
      (a - algebraMap base_field K (P.val a)) * c +
        algebraMap base_field K (P.val a) * (c - algebraMap base_field K (P.val c)) := by
    rw [map_mul]; ring
  rw [e]
  apply L.to_add_valuation_1 base_field K P 1
  · have := place_bound_const_mul L h1 hc
    rwa [add_zero] at this
  · have := place_bound_const_mul L hk h2
    rwa [zero_add] at this

theorem place_condition_pow (L : Bou_101) {P : Place_1 base_field K} {a : K} (ha : P.finrank_le_sum_local_contributions 0 a) (m : ℕ) :
    P.finrank_le_sum_local_contributions 0 (a ^ m) :=
  local_condition_zero_of_mem L (pow_mem (mem_ring_of_order_nonneg L ha) m)

theorem valuation_bound_of_curve_expansion (L : Bou_101) {P : Place_1 base_field K} {a : K} (ha : P.finrank_le_sum_local_contributions 0 a) (m : ℕ) :
    P.val (a ^ m) = P.val a ^ m := by
  induction m with
  | zero => simpa using constant_mem_and_eval L P 1
  | succ m ih => rw [pow_succ, residue_congr_mul L (place_condition_pow L ha m) ha, ih, pow_succ]

theorem has_value_at_prod (L : Bou_101) {P : Place_1 base_field K} {ι : Type} (S : Finset ι) (f : ι → K)
    (hf : ∀ i, P.finrank_le_sum_local_contributions 0 (f i)) : P.val (∏ i ∈ S, f i) = ∏ i ∈ S, P.val (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using constant_mem_and_eval L P 1
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      residue_congr_mul L (hf a) (local_condition_zero_of_mem L (prod_mem fun i _ => mem_ring_of_order_nonneg L (hf i))), ih]

theorem local_contribution_bound (L : Bou_101) (hV : Val.EquivariantRadialContraction) {X : Frame base_field K} {s : ℕ} {b : Fin s → base_field}
    (hB : PolynomialIdentityWitness X b) (y : Place_1 base_field K) (hy : y.finrank_le_sum_local_contributions 0 X.x) : y.finrank_le_sum_local_contributions (X.K y) (exists_real_invertible_intertwiner X b) := by
  obtain ⟨-, -, -, -, hO⟩ := hV.relation_of_nonmembership base_field K X s b hB
  have hc := L.field_extension_condition_31 base_field K y X.x hy
  obtain ⟨-, -, hK, hK0, -⟩ := (hO y).2 _ hc
  have hmem : ∀ l, X.x - algebraMap base_field K (b l) ∈ y.R := fun l =>
    y.R.sub_mem (mem_ring_of_order_nonneg L hy) (y.coefficient_map_eq _)
  have h_mem_588 : ∀ S : Finset (Fin s), y.finrank_le_sum_local_contributions 0 (∏ l ∈ S, (X.x - algebraMap base_field K (b l))) :=
    fun S => local_condition_zero_of_mem L (prod_mem fun l _ => hmem l)
  by_cases hcb : y.val X.x ∈ Set.range b
  · obtain ⟨i0, mul_vec_mem_kernel⟩ := hcb
    unfold exists_real_invertible_intertwiner
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have h1 : y.finrank_le_sum_local_contributions (X.K y) (X.x - algebraMap base_field K (b i0)) := by
      rw [mul_vec_mem_kernel]
      by_cases h0 : X.x - algebraMap base_field K (y.val X.x) = 0
      · left; exact h0
      · right; rw [hK]; omega
    have h2 := place_bound_const_mul L h1 (h_mem_588 (Finset.univ.erase i0))
    rwa [add_zero] at h2
  · rw [hK0 hcb]
    exact h_mem_588 Finset.univ

theorem twisted_local_contribution (L : Bou_101) (hV : Val.EquivariantRadialContraction) {X : Frame base_field K} {s : ℕ} {b : Fin s → base_field}
    (hB : PolynomialIdentityWitness X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : Place_1 base_field K)
    (hy : y.finrank_le_sum_local_contributions 0 X.x) : y.finrank_le_sum_local_contributions 0 (φ * exists_real_invertible_intertwiner X b ^ w) := by
  have h1 : y.finrank_le_sum_local_contributions (-((w : ℤ) * X.K y)) φ := by
    have := (L.algebraic_extension_condition_1 base_field K (((w : ℤ)) • X.K + 0) φ).mp hφ y
    simpa using this
  have h2 := local_bound_pow L (local_contribution_bound L hV hB y hy) w
  have := place_bound_const_mul L h1 h2
  rwa [neg_add_cancel] at this

theorem elliptic_relation_descent (L : Bou_101) {X : Frame base_field K} (hx : Transcendental base_field X.x) (x0 : base_field)
    (T : Finset (Place_1 base_field K)) (hT : ∀ y ∈ T, y.finrank_le_sum_local_contributions 1 (X.x - algebraMap base_field K x0)) :
    T.card ≤ finrank_adjoin_le_card_of_galois_labels X := by
  have hu0 : X.x - algebraMap base_field K x0 ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero] at h
    rw [h]
    exact isAlgebraic_algebraMap x0
  have eq_zero_of_rat_mul_integral : (X.x - algebraMap base_field K x0)⁻¹ ≠ 0 := inv_ne_zero hu0
  have hxe : X.x = ((X.x - algebraMap base_field K x0)⁻¹)⁻¹ + algebraMap base_field K x0 := by
    rw [inv_inv]; ring
  have hnc : ∀ c : base_field, (X.x - algebraMap base_field K x0)⁻¹ ≠ algebraMap base_field K c := by
    intro c hc
    apply hx
    rw [hxe, hc, ← map_inv₀, ← map_add]
    exact isAlgebraic_algebraMap _
  obtain ⟨-, h_loc_22298⟩ := L.divisor_degree_1 base_field K _ hnc
  have hadj : base_field⟮(X.x - algebraMap base_field K x0)⁻¹⟯ = base_field⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (sub_mem (mem_adjoin_simple_self base_field X.x)
        (IntermediateField.algebraMap_mem _ x0))
    · rw [adjoin_simple_le_iff]
      have h := add_mem (inv_mem (mem_adjoin_simple_self base_field ((X.x - algebraMap base_field K x0)⁻¹)))
        (IntermediateField.algebraMap_mem base_field⟮(X.x - algebraMap base_field K x0)⁻¹⟯ x0)
      rwa [← hxe] at h
  have hfin := L.algebraic_relation base_field K _ eq_zero_of_rat_mul_integral
  have height_ratio_le : ∀ P : Place_1 base_field K, (IntermediateFieldIndependence_2.hol_100 base_field (X.x - algebraMap base_field K x0)⁻¹) P =
      P.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap base_field K x0)⁻¹ := by
    intro P
    unfold IntermediateFieldIndependence_2.hol_100 CartierDivisor.witt_vector_of_family
    rw [dif_pos (show (Function.support fun P : Place_1 base_field K =>
      P.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap base_field K x0)⁻¹).Finite from hfin)]
    rfl
  have h_loc_11950 : ∀ y ∈ T, y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap base_field K x0)⁻¹ ≤ -1 := by
    intro y hy
    have h1 := L.intermediate_field_polynomial_condition_holds_6 base_field K y _ _ eq_zero_of_rat_mul_integral hu0
    rw [inv_mul_cancel₀ hu0, valuation_exponent_one L] at h1
    rcases hT y hy with h | h
    · exact absurd h hu0
    · omega
  have hsub : T ⊆ (IntermediateFieldIndependence_2.hol_100 base_field (X.x - algebraMap base_field K x0)⁻¹).support := by
    intro y hy
    rw [Finsupp.mem_support_iff, height_ratio_le]
    have := h_loc_11950 y hy
    omega
  have key : (T.card : ℤ) ≤ (IntermediateFieldIndependence_2.hol_100 base_field (X.x - algebraMap base_field K x0)⁻¹).divisor_degree_1 := by
    unfold CartierDivisor.divisor_degree_1 Finsupp.sum
    calc (T.card : ℤ) = ∑ y ∈ T, (1 : ℤ) := by simp
      _ ≤ ∑ y ∈ T, max 0 (-((IntermediateFieldIndependence_2.hol_100 base_field (X.x - algebraMap base_field K x0)⁻¹) y)) :=
          Finset.sum_le_sum fun y hy => by
            rw [height_ratio_le]
            have := h_loc_11950 y hy
            omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [h_loc_22298] at key
  unfold finrank_adjoin_le_card_of_galois_labels
  rw [← hadj]
  exact_mod_cast key

theorem coordinate_representation_binop {s : ℕ} (d M : Fin s → ℝ) (a C : ℝ) (w : ℕ) (i : Fin s) (ha : 0 ≤ a)
    (has_matrix_derivative_at_ratio : ∀ l, 0 ≤ d l) (hC : 0 ≤ C) (h_loc_23842 : ∀ l, d l ≤ C * M l) (h_loc_12217 : ∀ l, M i ≤ M l)
    (first_period_eq : ∀ l, 0 ≤ M l) (h_loc_11712 : a * (⨅ l, d l) ^ w ≤ 1) :
    a * (∏ l, d l) ^ w ≤ (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
  have eva_108 : Nonempty (Fin s) := ⟨i⟩
  obtain ⟨m, hm⟩ := exists_eq_ciInf_of_finite (f := d)
  rw [← hm] at h_loc_11712
  have h_ne_zero_368 : 0 ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l :=
    mul_nonneg (pow_nonneg hC _) (Finset.prod_nonneg fun l _ => first_period_eq l)
  have hD : ∏ l, d l ≤ d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) := by
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ m)]
    apply mul_le_mul_of_nonneg_left _ (has_matrix_derivative_at_ratio m)
    calc ∏ l ∈ Finset.univ.erase m, d l ≤ ∏ l ∈ Finset.univ.erase m, (C * M l) :=
          Finset.prod_le_prod₀ (fun l _ => has_matrix_derivative_at_ratio l) (fun l _ => h_loc_23842 l)
      _ = C ^ (s - 1) * ∏ l ∈ Finset.univ.erase m, M l := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
            (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
      _ ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
          by_cases hmi : m = i
          · rw [hmi]
          · rw [← Finset.mul_prod_erase (Finset.univ.erase m) M
              (Finset.mem_erase.mpr ⟨Ne.symm hmi, Finset.mem_univ i⟩),
              ← Finset.mul_prod_erase (Finset.univ.erase i) M
              (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩), Finset.erase_right_comm]
            exact mul_le_mul_of_nonneg_right (h_loc_12217 m) (Finset.prod_nonneg fun l _ => first_period_eq l)
  calc a * (∏ l, d l) ^ w
      ≤ a * (d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l)) ^ w :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => has_matrix_derivative_at_ratio l) hD w) ha
    _ = (a * d m ^ w) * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
        rw [mul_pow]; ring
    _ ≤ 1 * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w :=
        mul_le_mul_of_nonneg_right h_loc_11712 (pow_nonneg h_ne_zero_368 w)
    _ = _ := one_mul _

theorem card_progression_hits_le {s : ℕ} (b : Fin s → base_field) (c e : base_field) (he : e ≠ 0) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun l : ℕ => c + (l : base_field) * e ∈ Set.range b)).card ≤ s := by
  calc _ ≤ (Finset.univ.image b).card := by
        apply Finset.card_le_card_of_injOn (fun l : ℕ => c + (l : base_field) * e)
        · intro l hl
          rw [Finset.mem_coe, Finset.mem_filter] at hl
          obtain ⟨-, k, hk⟩ := hl
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨k, Finset.mem_univ _, hk⟩
        · intro l _ l' _ h
          have h' : (l : base_field) * e = (l' : base_field) * e := add_left_cancel h
          have : (l : base_field) = l' := mul_right_cancel₀ he h'
          exact_mod_cast this
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = s := Finset.card_fin s

theorem nonarchimedean_sum_le {ι : Type} (v : AbsoluteValue base_field ℝ) (hna : IsNonarchimedean v) (T : Finset ι)
    (g : ι → base_field) (t : ℝ) (ht : 0 ≤ t) (h : ∀ y ∈ T, v (g y) ≤ t) : v (∑ y ∈ T, g y) ≤ t := by
  induction T using Finset.induction_on with
  | empty => simpa using ht
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a T))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem exi_109 (L : Bou_101) (hV : Val.EquivariantRadialContraction) {X : Frame base_field K} {s : ℕ} {b : Fin s → base_field}
    (hB : PolynomialIdentityWitness X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (N : ℕ) (v : AbsoluteValue base_field ℝ)
    (h_loc_11712 : WittCoordinateLift v X b N w φ) (n : ℕ) (i j : Fin s) (l : ℕ) (hl : l ≤ N)
    (hx0 : b i + l * (b j - b i) ∉ Set.range b) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ l', v (b i + l * (b j - b i) - b l') ≤ C * max (v (b i - b j)) (v (b i - b l'))) :
    ∃ T : Finset (Place_1 base_field K), T.card ≤ finrank_adjoin_le_card_of_galois_labels X ∧
      (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ n)).eval (b i + l * (b j - b i)) =
        ∑ y ∈ T, y.val ((φ * exists_real_invertible_intertwiner X b ^ w) ^ n) ∧
      ∀ y ∈ T, v (y.val ((φ * exists_real_invertible_intertwiner X b ^ w) ^ n)) ≤
        ((C ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ w) ^
          n := by
  obtain ⟨trace_bound_of_entry_bounds, -, -, hfinite, hO⟩ := hV.relation_of_nonmembership base_field K X s b hB
  have hreg : ∀ y : Place_1 base_field K, y.finrank_le_sum_local_contributions 0 X.x → y.finrank_le_sum_local_contributions 0 ((φ * exists_real_invertible_intertwiner X b ^ w) ^ n) := fun y hy =>
    place_condition_pow L (twisted_local_contribution L hV hB hφ y hy) n
  have htv := hV.absolute_value_compatibility_18 base_field K X s b hB _ hreg _ hx0
  have hfin := hfinite (b i + l * (b j - b i))
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · exact elliptic_relation_descent L trace_bound_of_entry_bounds _ _ (fun y hy => hfin.mem_toFinset.mp hy)
  · rw [htv]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  · intro y hy
    have hy1 := hfin.mem_toFinset.mp hy
    obtain ⟨hy0, hyv, -, hK0, -⟩ := (hO y).2 _ hy1
    have h_loc_4094 : y.finrank_le_sum_local_contributions 0 φ := by
      have := (L.algebraic_extension_condition_1 base_field K (((w : ℤ)) • X.K + 0) φ).mp hφ y
      simpa [hK0 hx0] using this
    have hmem : ∀ l', y.finrank_le_sum_local_contributions 0 (X.x - algebraMap base_field K (b l')) := fun l' =>
      local_condition_zero_of_mem L (y.R.sub_mem (mem_ring_of_order_nonneg L hy0) (y.coefficient_map_eq _))
    have h_loc_22647 : y.finrank_le_sum_local_contributions 0 (exists_real_invertible_intertwiner X b) :=
      local_condition_zero_of_mem L (prod_mem fun l' _ => mem_ring_of_order_nonneg L (hmem l'))
    have hψ : y.finrank_le_sum_local_contributions 0 (φ * exists_real_invertible_intertwiner X b ^ w) := by
      have := place_bound_const_mul L h_loc_4094 (place_condition_pow L h_loc_22647 w)
      rwa [add_zero] at this
    have h_ne_zero_17 : ∀ l', y.val (X.x - algebraMap base_field K (b l')) = b i + l * (b j - b i) - b l' := by
      intro l'
      apply transfer_of_surjective_reindexing L
      have e : X.x - algebraMap base_field K (b l') - algebraMap base_field K (b i + l * (b j - b i) - b l') =
          X.x - algebraMap base_field K (b i + l * (b j - b i)) := by
        rw [map_sub (algebraMap base_field K) (b i + l * (b j - b i))]; ring
      rw [e]
      exact hy1
    have h_loc_15804 : y.val (exists_real_invertible_intertwiner X b) = ∏ l', (b i + l * (b j - b i) - b l') := by
      unfold exists_real_invertible_intertwiner
      rw [has_value_at_prod L _ _ hmem]
      exact Finset.prod_congr rfl (fun l' _ => h_ne_zero_17 l')
    rw [valuation_bound_of_curve_expansion L hψ, residue_congr_mul L h_loc_4094 (place_condition_pow L h_loc_22647 w), valuation_bound_of_curve_expansion L h_loc_22647, h_loc_15804, map_pow]
    apply pow_le_pow_left₀ (v.nonneg _) _ n
    rw [map_mul, map_pow, map_prod]
    have h_loc_7019 := h_loc_11712 y ⟨hy0, i, j, l, hl, hyv⟩
    rw [hyv] at h_loc_7019
    refine coordinate_representation_binop (fun l' => v (b i + l * (b j - b i) - b l'))
      (fun l' => max (v (b i - b j)) (v (b i - b l'))) _ C w i (v.nonneg _) (fun _ => v.nonneg _)
      hC hd ?_ (fun _ => (v.nonneg _).trans (le_max_left _ _)) h_loc_7019
    intro l'
    rw [sub_self, map_zero]
    exact max_le (le_max_left _ _) ((v.nonneg _).trans (le_max_left _ _))

end number_field_abs_value_estimate

theorem number_field_abs_value_estimate : nonarchimedean_bound_of_interpolation := by
  intro L hV _ hI N₀ N w
  refine ⟨(N₀ : ℝ) * (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) * ((N : ℝ) + 1) ^ (N + 1), ?_⟩
  intro K _ _ _ X s b hB exists_weighted_homogeneous_monic_relation hN hw v φ hφ h_loc_11712 n form_nonneg_of_mem hnN
  have hfp := (hV.extend_atlas_at_index base_field K X s b hB w φ hφ n).2
  have hsN : s ≤ N₀ := by omega
  have h_le_4383 : finrank_adjoin_le_card_of_galois_labels X ≤ N₀ := by omega
  have hlt : ∀ (i j : Fin s), j ≠ i → (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ n)).natDegree <
      ((Finset.range (N + 1)).filter
        (fun l : ℕ => b i + (l : base_field) * (b j - b i) ∉ Set.range b)).card := by
    intro i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have h1 := number_field_abs_value_estimate.card_progression_hits_le b (b i) (b j - b i) he N
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
      (fun l : ℕ => b i + (l : base_field) * (b j - b i) ∈ Set.range b)
    rw [Finset.card_range] at h2
    have h3 : (s - 2) * w * n ≤ w * N₀ ^ 2 := by
      calc (s - 2) * w * n ≤ N₀ * w * N₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hnN
        _ = w * N₀ ^ 2 := by ring
    generalize (s - 2) * w * n = A at hfp h3
    generalize w * N₀ ^ 2 = B at h3 hN
    omega
  have hΛ : ∀ (i j : Fin s), ∀ l ∈ (Finset.range (N + 1)).filter
      (fun l : ℕ => b i + (l : base_field) * (b j - b i) ∉ Set.range b),
      l ≤ N ∧ b i + (l : base_field) * (b j - b i) ∉ Set.range b := by
    intro i j l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    exact ⟨by omega, hl.2⟩
  constructor
  · intro hna i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hg := (hI v _ (b i) (b j - b i) N _
      ((∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n)) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).1 hna
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      rw [one_mul]
      exact hg
    · obtain ⟨h_ne_zero_180, hx0⟩ := hΛ i j l hl
      obtain ⟨T, -, heq, noe_100⟩ := number_field_abs_value_estimate.exi_109 L hV hB hφ N v h_loc_11712 n i j l h_ne_zero_180 hx0 1 zero_le_one
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e, one_mul]
          refine (hna _ _).trans (max_le (le_max_right _ _) ?_)
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i)]
          have level_ne_one : v (l : base_field) ≤ 1 :=
            IsNonarchimedean.apply_natCast_le_one (n := l) (by simp) (by simp) hna
          calc v (l : base_field) * v (b i - b j) ≤ 1 * v (b i - b j) :=
                mul_le_mul_of_nonneg_right level_ne_one (v.nonneg _)
            _ ≤ _ := by rw [one_mul]; exact le_max_left _ _)
      rw [heq]
      have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
        Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
      refine number_field_abs_value_estimate.nonarchimedean_sum_le v hna T _ _ (pow_nonneg hP0 _) (fun y hy => ?_)
      have := noe_100 y hy
      rwa [one_pow, one_mul, ← pow_mul] at this
  · intro h_loc_1904 i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
      Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
    have hg := (hI v _ (b i) (b j - b i) N _
      ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
        max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).2 h_loc_1904
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have ten_101 : ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
          max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n =
          (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n) := by
        rw [← pow_mul, mul_pow]
      have hx : (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) ≤ (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hN1 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hnN))
      rw [ten_101] at hg
      have lie_103 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
      have h_lt_359 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (N + 1) := pow_nonneg (by linarith) _
      calc 1 * pow_dvd_of_mem_sup_span (⇑v) (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ n)) (b i) (v (b i - b j))
          ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) := by
            rw [one_mul]; exact hg
        _ ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ N₀) ^ (w * N₀) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hx (pow_nonneg hP0 _)) lie_103) h_lt_359
        _ = _ := by ring
    · obtain ⟨h_ne_zero_180, hx0⟩ := hΛ i j l hl
      have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      obtain ⟨T, hT, heq, noe_100⟩ := number_field_abs_value_estimate.exi_109 L hV hB hφ N v h_loc_11712 n i j l h_ne_zero_180 hx0 _ hN1
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e]
          refine (v.add_le _ _).trans ?_
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i), h_loc_1904 l]
          have h1 : v (b i - b l') ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_right _ _
          have h2 : v (b i - b j) ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_left _ _
          have h3 : (l : ℝ) ≤ N := by exact_mod_cast h_ne_zero_180
          have h4 : (0 : ℝ) ≤ v (b i - b j) := v.nonneg _
          have h5 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          nlinarith)
      rw [heq]
      refine (AbsoluteValue.sum_le v _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ noe_100).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg (mul_nonneg (pow_nonneg hN1 _)
        (Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _))) _) _)
      exact_mod_cast hT.trans h_le_4383

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
