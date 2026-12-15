import P.SeparatingFormFamily_M29179

noncomputable section

namespace w_arith.distance_configuration_condition

open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1
open Equiv

namespace valuation_interval_condition

structure Loc {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (t : F) : Prop where
  t0 : t ≠ 0
  lt : v t < 1
  D1 : ∀ g, v (D g) ≤ v g * (v t)⁻¹
  padic_field_derivation : ∀ g, v g ≤ 1 → v (D g) ≤ 1
  δle : ∀ g, v (δ g) ≤ v g
  algebraic_relation_of_cofinite_specializations : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1

end valuation_interval_condition

namespace valuation_interval_condition

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def mk (p : ℝ × ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem lex_real_part_of_pair (p : ℝ × ℤ) : eta_100 (mk p) = p.1 := by
  simp [eta_100, mk]

theorem mem_level_of_galois_compatibility (p : ℝ × ℤ) : sum_109 (mk p) = -p.2 := by
  simp [sum_109, mk]

theorem mk_ne_zero_1 (p : ℝ × ℤ) : mk p ≠ 0 := WithZero.coe_ne_zero

theorem compatible_correspondences_mul (p q : ℝ × ℤ) : mk p * mk q = mk (p + q) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem exists_inverse_conjugate_lattice (p : ℝ × ℤ) : (mk p)⁻¹ = mk (-p) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem mk_zero_zero_1 : mk 0 = 1 := by
  unfold mk; rfl

theorem eq_lex_coordinates_of_ne_zero {a : Γ} (ha : a ≠ 0) : a = mk (eta_100 a, -sum_109 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [mk, eta_100, sum_109]

theorem mk_lt_mk_iff_1 (p q : ℝ × ℤ) : mk p < mk q ↔ toLex p < toLex q := by
  unfold mk
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.ofAdd_lt

theorem sum_compl_eq_zero_of_nonneg : sum_109 (0 : Γ) = 0 := by simp [sum_109]

theorem ratio_multiplier_zero : eta_100 (0 : Γ) = 0 := by simp [eta_100]

theorem mul_103 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  rw [eq_lex_coordinates_of_ne_zero ha, eq_lex_coordinates_of_ne_zero hb, compatible_correspondences_mul]
  simp only [mem_level_of_galois_compatibility, Prod.snd_add]; ring

theorem val_131 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  rw [eq_lex_coordinates_of_ne_zero ha, eq_lex_coordinates_of_ne_zero hb, compatible_correspondences_mul]
  simp only [lex_real_part_of_pair, Prod.fst_add]

theorem sum_104 (a : Γ) : sum_109 a⁻¹ = -sum_109 a := by
  by_cases ha : a = 0
  · simp [ha, sum_compl_eq_zero_of_nonneg]
  · rw [eq_lex_coordinates_of_ne_zero ha, exists_inverse_conjugate_lattice]
    simp only [mem_level_of_galois_compatibility, Prod.snd_neg]

theorem val_102 (a : Γ) : eta_100 a⁻¹ = -eta_100 a := by
  by_cases ha : a = 0
  · simp [ha, ratio_multiplier_zero]
  · rw [eq_lex_coordinates_of_ne_zero ha, exists_inverse_conjugate_lattice]
    simp only [lex_real_part_of_pair, Prod.fst_neg]

theorem order_one_of_is_big_o : sum_109 (1 : Γ) = 0 := by
  rw [← mk_zero_zero_1, mem_level_of_galois_compatibility]; simp

theorem multiplier_one : eta_100 (1 : Γ) = 0 := by
  rw [← mk_zero_zero_1, lex_real_part_of_pair]; simp

theorem sum_compl_coordinates_pow (a : Γ) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, sum_compl_eq_zero_of_nonneg]
    · rw [pow_succ, mul_103 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem matrix_bounds_of_pow (a : Γ) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, ratio_multiplier_zero]
    · rw [pow_succ, val_131 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem valuation_order_zpow (a : Γ) (n : ℤ) : sum_109 (a ^ n) = n * sum_109 a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, sum_compl_coordinates_pow]
  | negSucc k => rw [zpow_negSucc, sum_104, sum_compl_coordinates_pow, Int.negSucc_eq]; push_cast; ring

theorem multiplier_pow (a : Γ) (n : ℤ) : eta_100 (a ^ n) = n * eta_100 a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, matrix_bounds_of_pow]; push_cast; ring
  | negSucc k => rw [zpow_negSucc, val_102, matrix_bounds_of_pow, Int.negSucc_eq]; push_cast; ring

theorem sum_compl_coordinates_map_div {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a / b) = sum_109 a - sum_109 b := by
  rw [div_eq_mul_inv, mul_103 ha (inv_ne_zero hb), sum_104]; ring

theorem lex_value_ext {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : eta_100 a = eta_100 b) (ho : sum_109 a = sum_109 b) :
    a = b := by
  rw [eq_lex_coordinates_of_ne_zero ha, eq_lex_coordinates_of_ne_zero hb, hl, ho]

theorem valuation_aeval_lt_one_iff_mem_span {a : Γ} (ha : a ≠ 0) : a < 1 ↔ eta_100 a < 0 ∨ (eta_100 a = 0 ∧ 0 < sum_109 a) := by
  conv_lhs => rw [eq_lex_coordinates_of_ne_zero ha, ← mk_zero_zero_1, mk_lt_mk_iff_1, Prod.Lex.toLex_lt_toLex]
  simp only [Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem lt_one_of_level_neg_1 {a : Γ} (ha : a ≠ 0) (h : eta_100 a < 0) : a < 1 :=
  (valuation_aeval_lt_one_iff_mem_span ha).mpr (Or.inl h)

theorem log_neg_of_lt_one {a : Γ} (ha : a ≠ 0) (h1 : a < 1) (h0 : sum_109 a = 0) : eta_100 a < 0 := by
  rcases (valuation_aeval_lt_one_iff_mem_span ha).mp h1 with h | ⟨_, h2⟩
  · exact h
  · omega

theorem order_one_nonzero_small {v : Valuation F Γ} (hP : ∀ g, eta_100 (v g) = 0) {t : F} (ht : sum_109 (v t) = 1) :
    t ≠ 0 ∧ v t < 1 := by
  have t0 : t ≠ 0 := by
    rintro rfl; rw [map_zero, sum_compl_eq_zero_of_nonneg] at ht; exact absurd ht (by norm_num)
  refine ⟨t0, (valuation_aeval_lt_one_iff_mem_span ((Valuation.ne_zero_iff v).mpr t0)).mpr (Or.inr ⟨hP t, by omega⟩)⟩

theorem valuation_eq_uniformizer_pow {v : Valuation F Γ} (hP : ∀ g, eta_100 (v g) = 0) {t : F} (ht : sum_109 (v t) = 1)
    {g : F} (hg : g ≠ 0) : v g = v t ^ sum_109 (v g) := by
  have t0 := (order_one_nonzero_small hP ht).1
  refine lex_value_ext ((Valuation.ne_zero_iff v).mpr hg)
    (zpow_ne_zero _ ((Valuation.ne_zero_iff v).mpr t0)) ?_ ?_
  · rw [multiplier_pow, hP, hP]; ring
  · rw [valuation_order_zpow, ht]; ring

theorem valuation_le_zpow_iff_order {v : Valuation F Γ} (hP : ∀ g, eta_100 (v g) = 0) {t : F} (ht : sum_109 (v t) = 1)
    {g : F} (hg : g ≠ 0) (n : ℤ) : v g ≤ v t ^ n ↔ n ≤ sum_109 (v g) := by
  obtain ⟨t0, tendsto_coeff_sum_smul⟩ := order_one_nonzero_small hP ht
  have sum_vanishes_iff_on_uniqueness_sets : 0 < v t := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr t0)
  conv_lhs => rw [valuation_eq_uniformizer_pow hP ht hg]
  exact zpow_le_zpow_iff_right_of_lt_one₀ sum_vanishes_iff_on_uniqueness_sets tendsto_coeff_sum_smul

theorem derivation_order_estimate {D : Derivation K F F} {v : Valuation F Γ} {δ : F → F} {t : F}
    (hP : Place_1 K v) (ht : sum_109 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → 0 ≤ sum_109 (v (D g))) ∧
      -1 ≤ sum_109 (v (D g)) - sum_109 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) : Loc D v δ t := by
  obtain ⟨t0, tendsto_coeff_sum_smul⟩ := order_one_nonzero_small hP.1 ht
  have first_factor_relation_of_product : v t ≠ 0 := (Valuation.ne_zero_iff v).mpr t0
  refine ⟨t0, tendsto_coeff_sum_smul, fun g => ?_, fun g hg => ?_, hδ, fun c hc => ?_⟩
  · by_cases h_loc_2606 : D g = 0
    · rw [h_loc_2606, map_zero]; exact zero_le'
    have hg : g ≠ 0 := by rintro rfl; exact h_loc_2606 (map_zero D)
    have h1 := (hD g h_loc_2606).2
    have e : v g * (v t)⁻¹ = v t ^ (sum_109 (v g) - 1) := by
      conv_lhs => rw [valuation_eq_uniformizer_pow hP.1 ht hg]
      rw [zpow_sub₀ first_factor_relation_of_product, zpow_one, div_eq_mul_inv]
    rw [e, valuation_le_zpow_iff_order hP.1 ht h_loc_2606]; omega
  · by_cases h_loc_2606 : D g = 0
    · rw [h_loc_2606, map_zero]; exact zero_le'
    have hg0 : g ≠ 0 := by rintro rfl; exact h_loc_2606 (map_zero D)
    have h0 : 0 ≤ sum_109 (v g) := by
      rw [← valuation_le_zpow_iff_order hP.1 ht hg0 0, zpow_zero]; exact hg
    have := (hD g h_loc_2606).1 h0
    rw [← zpow_zero (v t), valuation_le_zpow_iff_order hP.1 ht h_loc_2606]; exact this
  · have hc' : algebraMap K F c ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hc
    rw [valuation_eq_uniformizer_pow hP.1 ht hc', hP.2 c, zpow_zero]

def PeriodUniformization (w v : Valuation F Γ) (g : F) : Prop := sum_109 (w g) = sum_109 (v g)

theorem PeriodUniformization.mul {w v : Valuation F Γ} {g h : F} (h1 : PeriodUniformization w v g) (h2 : PeriodUniformization w v h) :
    PeriodUniformization w v (g * h) := by
  unfold PeriodUniformization at *
  by_cases hg : g = 0
  · simp [hg]
  by_cases hh : h = 0
  · simp [hh]
  rw [map_mul, map_mul, mul_103 ((Valuation.ne_zero_iff w).mpr hg)
    ((Valuation.ne_zero_iff w).mpr hh),
    mul_103 ((Valuation.ne_zero_iff v).mpr hg) ((Valuation.ne_zero_iff v).mpr hh), h1, h2]

theorem PeriodUniformization.exi_104 {w v : Valuation F Γ} {g : F} (h1 : PeriodUniformization w v g) : PeriodUniformization w v g⁻¹ := by
  unfold PeriodUniformization at *
  rw [map_inv₀, map_inv₀, sum_104, sum_104, h1]

theorem PeriodUniformization.hol_100 {w v : Valuation F Γ} {g h : F} (h1 : PeriodUniformization w v g) (h2 : PeriodUniformization w v h) :
    PeriodUniformization w v (g / h) := by
  rw [div_eq_mul_inv]; exact h1.mul h2.exi_104

theorem PeriodUniformization.pow {w v : Valuation F Γ} {g : F} (h1 : PeriodUniformization w v g) (n : ℕ) : PeriodUniformization w v (g ^ n) := by
  unfold PeriodUniformization at *
  rw [map_pow, map_pow, sum_compl_coordinates_pow, sum_compl_coordinates_pow, h1]

theorem PeriodUniformization.exi_106 {w v : Valuation F Γ} {g : F} (h1 : PeriodUniformization w v g) : PeriodUniformization w v (-g) := by
  unfold PeriodUniformization at *
  rw [Valuation.map_neg, Valuation.map_neg]; exact h1

theorem PeriodUniformization.tendsto_of_flat_valuation_transfer {w v : Valuation F Γ} : PeriodUniformization w v (1 : F) := by
  unfold PeriodUniformization; rw [map_one, map_one]

theorem PeriodUniformization.algebraic_relation_of_cofinite_specializations {w v : Valuation F Γ} (hw : ∀ c : K, sum_109 (w (algebraMap K F c)) = 0)
    (wed_100 : ∀ c : K, sum_109 (v (algebraMap K F c)) = 0) (c : K) : PeriodUniformization w v (algebraMap K F c) := by
  unfold PeriodUniformization; rw [hw c, wed_100 c]

theorem PeriodUniformization.linear_differential_operator_identity {w v : Valuation F Γ} (hw : ∀ c : K, sum_109 (w (algebraMap K F c)) = 0)
    (wed_100 : ∀ c : K, sum_109 (v (algebraMap K F c)) = 0) (n : ℕ) : PeriodUniformization w v (n : F) := by
  rw [← map_natCast (algebraMap K F) n]; exact PeriodUniformization.algebraic_relation_of_cofinite_specializations hw wed_100 _

theorem PeriodUniformization.period_uniformization_nat_cast {w v : Valuation F Γ} (hw : ∀ c : K, sum_109 (w (algebraMap K F c)) = 0)
    (wed_100 : ∀ c : K, sum_109 (v (algebraMap K F c)) = 0) (n : ℕ) [n.AtLeastTwo] :
    PeriodUniformization w v (OfNat.ofNat n : F) := by
  rw [← map_ofNat (algebraMap K F) n]; exact PeriodUniformization.algebraic_relation_of_cofinite_specializations hw wed_100 _

theorem mem_bounded_multi_indices_of_mem {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (hN : 1 ≤ N) :
    x ∈ bounded_multi_indices N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · by_cases h : j = i <;> simp [h] <;> omega
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem quotient_mem_bounded_indices {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) : x / y ∈ bounded_multi_indices N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ => 0, fun _ => by simp, by simpa using hy0⟩
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, fun k => ?_, ?_⟩
  · have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, Ne.symm hij] <;> omega
  · rw [Fintype.prod_eq_mul i j hij]
    · simp [Ne.symm hij, div_eq_mul_inv]
    · intro k hk; simp [hk.1, hk.2]

def differential_terms (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) : List F :=
  LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
    eval_to_adjoin D δ (u ∘ σ) :: distinguished_field_element_5 D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c =>
      [local_parameter D (u ∘ σ) c, derivation_expansion_with_integral_remainder D δ (u ∘ σ) c]

theorem valuation_set_eq_bounded_indices (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) :
    valuation_set D δ u = bounded_multi_indices 100 (differential_terms D δ u) := rfl

variable {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F}

theorem differential_terms_subset_valuation_set {g : F} (hg : g ∈ differential_terms D δ u) : g ∈ valuation_set D δ u := by
  rw [valuation_set_eq_bounded_indices]; exact mem_bounded_multi_indices_of_mem hg (by norm_num)

theorem div_mem_valuation_set {x y : F} (hx : x ∈ differential_terms D δ u) (hy : y ∈ differential_terms D δ u) (hy0 : y ≠ 0) :
    x / y ∈ valuation_set D δ u := by
  rw [valuation_set_eq_bounded_indices]; exact quotient_mem_bounded_indices hx hy hy0 (by norm_num)

theorem coordinate_mem_differential_terms (i : Fin 4) : u i ∈ differential_terms D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))

theorem add_mem_differential_terms (i j : Fin 4) : u i + u j ∈ differential_terms D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem log_deriv_ratio_mem_terms (i j : Fin 4) : exists_integral_adjoint_separator D (u i / u j) ∈ differential_terms D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem differential_terms_perm_subset (σ : Perm (Fin 4)) {g : F}
    (hg : g ∈ eval_to_adjoin D δ (u ∘ σ) :: distinguished_field_element_5 D δ (u ∘ σ) :: ([0, 1, 1 / 7, 1 / 8] : List F).flatMap
      fun c => [local_parameter D (u ∘ σ) c, derivation_expansion_with_integral_remainder D δ (u ∘ σ) c]) : g ∈ differential_terms D δ u := by
  unfold differential_terms
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⇑σ, ?_, hg⟩)
  simp

theorem permuted_eval_mem_differential_terms (σ : Perm (Fin 4)) : eval_to_adjoin D δ (u ∘ σ) ∈ differential_terms D δ u := differential_terms_perm_subset σ (by simp)

theorem permuted_element_mem_differential_terms (σ : Perm (Fin 4)) : distinguished_field_element_5 D δ (u ∘ σ) ∈ differential_terms D δ u := differential_terms_perm_subset σ (by simp)

theorem local_parameter_mem_differential_terms (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    local_parameter D (u ∘ σ) c ∈ differential_terms D δ u :=
  differential_terms_perm_subset σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

theorem expansion_mem_differential_terms (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    derivation_expansion_with_integral_remainder D δ (u ∘ σ) c ∈ differential_terms D δ u :=
  differential_terms_perm_subset σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

end

end valuation_interval_condition


namespace valuation_interval_condition

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ : F → F} {t : F}

theorem local_parameter_bounds (H : Loc D v δ t) : 0 < v t ∧ 1 ≤ (v t)⁻¹ := by
  have h0 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 H.t0
  have hp : 0 < v t := lt_of_le_of_ne zero_le (Ne.symm h0)
  exact ⟨hp, (one_le_inv₀ hp).2 H.lt.le⟩

theorem mul_mem_add_weight {x y : F} {a b : Γ} (hx : v x ≤ a) (hy : v y ≤ b) : v (x * y) ≤ a * b := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem valuation_div_of_unit {x y : F} (hy : v y = 1) : v (x / y) = v x := by
  rw [map_div₀, hy, div_one]

theorem value_div_le_inv {x : F} (hx : v x ≤ 1) : v (x / t) ≤ (v t)⁻¹ := by
  rw [map_div₀, div_eq_mul_inv]; exact mul_le_of_le_one_left' hx

theorem value_nat_cast_eq_one (H : Loc D v δ t) {n : ℕ} (hn : (n : F) ≠ 0) : v (n : F) = 1 := by
  have e : (n : F) = algebraMap K F (n : K) := (map_natCast (algebraMap K F) n).symm
  rw [e]
  exact H.algebraic_relation_of_cofinite_specializations _ (fun h => hn (by rw [e, h, map_zero]))

theorem value_two_eq_one [CharZero F] (H : Loc D v δ t) : v (2 : F) = 1 := by
  have h := value_nat_cast_eq_one H (n := 2) (by norm_num)
  simpa using h

theorem local_log_derivative_bound (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (exists_integral_adjoint_separator D g) ≤ (v t)⁻¹ := by
  have wed_100 : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  unfold exists_integral_adjoint_separator
  rw [map_div₀, div_eq_mul_inv]
  calc v (D g) * (v g)⁻¹ ≤ v g * (v t)⁻¹ * (v g)⁻¹ := mul_le_mul' (H.D1 g) le_rfl
    _ = (v t)⁻¹ := by rw [mul_right_comm, mul_inv_cancel₀ wed_100, one_mul]

theorem valuation_separator_le_one (H : Loc D v δ t) {g : F} (hg : v g = 1) : v (exists_integral_adjoint_separator D g) ≤ 1 := by
  unfold exists_integral_adjoint_separator; rw [map_div₀, hg, div_one]; exact H.padic_field_derivation g hg.le

theorem local_log_deriv_le_one (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (δ g / g) ≤ 1 := by
  have wed_100 : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  rw [map_div₀, div_eq_mul_inv]
  calc v (δ g) * (v g)⁻¹ ≤ v g * (v g)⁻¹ := mul_le_mul' (H.δle g) le_rfl
    _ = 1 := mul_inv_cancel₀ wed_100

theorem log_deriv_determinant_identity {g G : F} (hg : g ≠ 0) (hG : G ≠ 0) :
    symbol D δ g G = δ g / g * exists_integral_adjoint_separator D G - δ G / G * exists_integral_adjoint_separator D g := by
  unfold symbol exists_integral_adjoint_separator; field_simp

theorem eval_to_adjoin_value_le [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (hB : 1 ≤ B) (hom : v (exists_integral_adjoint_separator D (b 0 / b 1)) ≤ B) :
    v (eval_to_adjoin D δ b) ≤ B := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  unfold eval_to_adjoin sec_103
  rw [valuation_div_of_unit hl, valuation_div_of_unit (value_two_eq_one H), log_deriv_determinant_identity hg hG]
  apply Valuation.map_sub_le
  · calc _ ≤ 1 * 1 := mul_mem_add_weight (local_log_deriv_le_one H hg) (show v (exists_integral_adjoint_separator D (b 1 / b 3)) ≤ 1 from le_of_eq hl)
      _ ≤ B := by rw [one_mul]; exact hB
  · calc _ ≤ 1 * B := mul_mem_add_weight (local_log_deriv_le_one H hG) hom
      _ = B := one_mul B

theorem valuation_local_parameter_le_inv_sq (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (is_term_binary_apply D b) ≤ (v t)⁻¹) (c : F) (hc : v c ≤ 1) :
    v (local_parameter D b c) ≤ (v t)⁻¹ * (v t)⁻¹ := by
  have hP := (local_parameter_bounds H).2
  unfold local_parameter
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · calc v (is_term_binary_apply D b) ≤ (v t)⁻¹ * 1 := by rw [mul_one]; exact htA
      _ ≤ _ := mul_le_mul' le_rfl hP
  · rw [valuation_div_of_unit hl]
    calc v (D (is_term_binary_apply D b)) ≤ v (is_term_binary_apply D b) * (v t)⁻¹ := H.D1 _
      _ ≤ _ := mul_le_mul' htA le_rfl
  · calc _ ≤ 1 * ((v t)⁻¹ * (v t)⁻¹) :=
        mul_mem_add_weight hc (by rw [map_pow, sq]; exact mul_le_mul' htA htA)
      _ = _ := one_mul _

theorem local_parameter_value_le_one (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (is_term_binary_apply D b) ≤ 1) (c : F) (hc : v c ≤ 1) : v (local_parameter D b c) ≤ 1 := by
  unfold local_parameter
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · exact htA
  · rw [valuation_div_of_unit hl]; exact H.padic_field_derivation _ htA
  · rw [map_mul, map_pow]; exact mul_le_one' hc (pow_le_one' htA 2)

theorem derivation_expansion_formula [CharZero F] (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (c : F) :
    derivation_expansion_with_integral_remainder D δ b c = δ (is_term_binary_apply D b) - δ (b 1 / b 3) / (b 1 / b 3) * (local_parameter D b c - is_term_binary_apply D b) +
      c * is_term_binary_apply D b * (δ (b 0 / b 1) / (b 0 / b 1)) := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have analytic_polynomial_condition_of_special_linear := hb 0
  have hb1 := hb 1
  have h_mem_2364 := hb 3
  have e1 : exists_integral_adjoint_separator D (b 1 / b 3) = lam D b := rfl
  have e2 : exists_integral_adjoint_separator D (b 0 / b 1) = is_term_binary_apply D b * lam D b := by
    show exists_integral_adjoint_separator D (b 0 / b 1) = exists_integral_adjoint_separator D (b 0 / b 1) / lam D b * lam D b
    field_simp
  unfold derivation_expansion_with_integral_remainder local_parameter eval_to_adjoin sec_103
  rw [log_deriv_determinant_identity hg hG, e1, e2]
  generalize δ (is_term_binary_apply D b) = exists_minor_with_bounded_coordinates_1
  generalize D (is_term_binary_apply D b) = log_product_ratio_le_matrix_bound
  generalize is_term_binary_apply D b = T
  field_simp
  ring

theorem expansion_value_le_max [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (_hB : 1 ≤ B) (htA : v (is_term_binary_apply D b) ≤ B) (c : F)
    (hc : v c ≤ 1) : v (derivation_expansion_with_integral_remainder D δ b c) ≤ max (v (local_parameter D b c)) B := by
  have hlo_200 : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  rw [derivation_expansion_formula b hb hlo_200 c]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · exact ((H.δle _).trans htA).trans (le_max_right _ _)
  · calc _ ≤ 1 * max (v (local_parameter D b c)) B :=
        mul_mem_add_weight (local_log_deriv_le_one H hG) (Valuation.map_sub_le v (le_max_left _ _) (htA.trans (le_max_right _ _)))
      _ = _ := one_mul _
  · calc _ ≤ 1 * B * 1 := mul_mem_add_weight (mul_mem_add_weight hc htA) (local_log_deriv_le_one H hg)
      _ ≤ _ := by rw [one_mul, mul_one]; exact le_max_right _ _

theorem valuation_local_parameter_le_inv [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm0 : 0 < m) (hm : v (b 0 / b 1) = v t ^ m) (hl : v (lam D b) = 1) :
    v (local_parameter D b ((m : F)⁻¹)) ≤ (v t)⁻¹ := by
  obtain ⟨hp, hP⟩ := local_parameter_bounds H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have exc_101 := H.t0
  have definable_is_homogeneous : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have hlo_200 : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨h, hh⟩ : ∃ h, h = b 0 / b 1 / t ^ m := ⟨_, rfl⟩
  have h_loc_18591 : v h = 1 := by
    rw [hh, map_div₀, hm, map_pow, div_self (pow_ne_zero _ hp.ne')]
  have h0 : h ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [h_loc_18591]; exact one_ne_zero)
  have h_loc_23313 : b 0 / b 1 = t ^ m * h := by
    rw [hh]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = D h / h := ⟨_, rfl⟩
  have hO : exists_integral_adjoint_separator D (b 0 / b 1) = m * D t / t + β := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hβ]
    unfold exists_integral_adjoint_separator
    rw [h_loc_23313, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have derivation_mem_2 : D (exists_integral_adjoint_separator D (b 0 / b 1)) = m * D (D t) / t - m * D t ^ 2 / t ^ 2 + D β := by
    rw [hO, map_add D, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have bounded_integral_weighted_coeff : local_parameter D b ((m : F)⁻¹) = (m * D t / t + β) / lam D b -
      (m * D t / t + β) * D (lam D b) / lam D b ^ 3 +
      (m * D (D t) / t + 2 * D t * β / t + D β + β ^ 2 / m) / lam D b ^ 2 := by
    have htA : is_term_binary_apply D b = exists_integral_adjoint_separator D (b 0 / b 1) / lam D b := rfl
    unfold local_parameter
    rw [htA, Derivation.leibniz_div, derivation_mem_2, hO]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [bounded_integral_weighted_coeff]
  have h_loc_9617 : v (D t) ≤ 1 := H.padic_field_derivation t H.lt.le
  have h_le_6947 : v (D (D t)) ≤ 1 := H.padic_field_derivation _ h_loc_9617
  have h_le_1699 : v β ≤ 1 := by rw [hβ, map_div₀, h_loc_18591, div_one]; exact H.padic_field_derivation h h_loc_18591.le
  have h_loc_12926 : v (D β) ≤ 1 := H.padic_field_derivation _ h_le_1699
  have hvm : v (m : F) = 1 := value_nat_cast_eq_one H definable_is_homogeneous
  have h_loc_15053 : v (m * D t / t + β) ≤ (v t)⁻¹ := by rw [← hO]; exact local_log_derivative_bound H hg
  have h_loc_19869 : v (D (lam D b)) ≤ 1 := H.padic_field_derivation _ hl.le
  have h_loc_12444 : v (lam D b ^ 3) = 1 := by rw [map_pow, hl, one_pow]
  have exc_100 : v (lam D b ^ 2) = 1 := by rw [map_pow, hl, one_pow]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · rw [valuation_div_of_unit hl]; exact h_loc_15053
  · rw [valuation_div_of_unit h_loc_12444]
    calc _ ≤ (v t)⁻¹ * 1 := mul_mem_add_weight h_loc_15053 h_loc_19869
      _ = _ := mul_one _
  · rw [valuation_div_of_unit exc_100]
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · apply value_div_le_inv
      calc _ ≤ 1 * 1 := mul_mem_add_weight hvm.le h_le_6947
        _ = 1 := one_mul 1
    · apply value_div_le_inv
      calc _ ≤ 1 * 1 * 1 := mul_mem_add_weight (mul_mem_add_weight (value_two_eq_one H).le h_loc_9617) h_le_1699
        _ = 1 := by rw [one_mul, one_mul]
    · exact h_loc_12926.trans hP
    · rw [map_div₀, hvm, div_one, map_pow]; exact (pow_le_one' h_le_1699 2).trans hP

theorem local_valuation_bounds [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm : v (b 0 / b 1) = v t ^ m) (h_arg_5711 : v (b 1 / b 3) = 1) (hl : v (lam D b) = 1) :
    v (is_term_binary_apply D b) ≤ (v t)⁻¹ ∧ v (eval_to_adjoin D δ b) ≤ (v t)⁻¹ ∧
    (∀ c : F, v c ≤ 1 → v (local_parameter D b c) ≤ (v t ^ 2)⁻¹) ∧
    (∀ c : F, v c ≤ 1 → v (derivation_expansion_with_integral_remainder D δ b c) ≤ max (v (local_parameter D b c)) (v t)⁻¹) ∧
    (m = 0 → v (is_term_binary_apply D b) ≤ 1 ∧ v (eval_to_adjoin D δ b) ≤ 1 ∧
      ∀ c : F, v c ≤ 1 → v (local_parameter D b c) ≤ 1 ∧ v (derivation_expansion_with_integral_remainder D δ b c) ≤ 1) ∧
    (0 < m → v (local_parameter D b ((m : F)⁻¹)) ≤ (v t)⁻¹) := by
  obtain ⟨hp, hP⟩ := local_parameter_bounds H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have htA : v (is_term_binary_apply D b) ≤ (v t)⁻¹ := by
    show v (exists_integral_adjoint_separator D (b 0 / b 1) / lam D b) ≤ _
    rw [valuation_div_of_unit hl]; exact local_log_derivative_bound H hg
  refine ⟨htA, eval_to_adjoin_value_le H b hb hl _ hP (local_log_derivative_bound H hg), fun c hc => ?_,
    fun c hc => expansion_value_le_max H b hb hl _ hP htA c hc, fun h0 => ?_,
    fun hm0 => valuation_local_parameter_le_inv H b hb m hm0 hm hl⟩
  · rw [← inv_pow, sq]; exact valuation_local_parameter_le_inv_sq H b hl htA c hc
  · have hm1 : v (b 0 / b 1) = 1 := by rw [hm, h0, pow_zero]
    have hom : v (exists_integral_adjoint_separator D (b 0 / b 1)) ≤ 1 := valuation_separator_le_one H hm1
    have h_le_7293 : v (is_term_binary_apply D b) ≤ 1 := by
      show v (exists_integral_adjoint_separator D (b 0 / b 1) / lam D b) ≤ _
      rw [valuation_div_of_unit hl]; exact hom
    refine ⟨h_le_7293, eval_to_adjoin_value_le H b hb hl 1 le_rfl hom, fun c hc => ⟨local_parameter_value_le_one H b hl h_le_7293 c hc, ?_⟩⟩
    exact (expansion_value_le_max H b hb hl 1 le_rfl h_le_7293 c hc).trans (max_le (local_parameter_value_le_one H b hl h_le_7293 c hc) le_rfl)

end

end valuation_interval_condition

namespace valuation_interval_condition

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem localized_indicator_weight_sub_eq {a : Γ} (h : a ≠ 0) : 0 < a := lt_of_le_of_ne zero_le' (Ne.symm h)

theorem local_order_mul (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    sum_109 (v (x * y)) = sum_109 (v x) + sum_109 (v y) := by
  rw [map_mul]; exact mul_103 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem invariant_sub (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    sum_109 (v (x / y)) = sum_109 (v x) - sum_109 (v y) := by
  rw [map_div₀]; exact sum_compl_coordinates_map_div ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem local_weight_of_prime_power (v : Valuation F Γ) (x : F) (n : ℕ) : sum_109 (v (x ^ n)) = n * sum_109 (v x) := by
  rw [map_pow]; exact sum_compl_coordinates_pow _ n


def isa_101 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem pair_swap_eq_comp_swaps (f : Fin 4 → F) : exi_116 f = f ∘ isa_101 := by
  funext i; fin_cases i <;> rfl

theorem coordinate_transform_involutive (f : Fin 4 → F) : exi_116 (exi_116 f) = f := by
  funext i; fin_cases i <;> rfl

theorem reindex_comp_perm (u : Fin 4 → F) (τ : Perm (Fin 4)) : exi_116 (u ∘ τ) = u ∘ ⇑(τ * isa_101) := by
  rw [pair_swap_eq_comp_swaps, Perm.coe_mul]; rfl

theorem valuation_le_coordinate_bound (w : Valuation F Γ) (f : Fin 4 → F) (i : Fin 4) : w (f i) ≤ n746359 w f :=
  Finset.le_sup (f := fun j => w (f j)) (Finset.mem_univ i)

theorem max_value_attained (w : Valuation F Γ) (f : Fin 4 → F) : ∃ i, n746359 w f = w (f i) := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => w (f j))
  exact ⟨i, h⟩

theorem quadruple_norm_perm (w : Valuation F Γ) (f : Fin 4 → F) (τ : Perm (Fin 4)) :
    n746359 w (f ∘ τ) = n746359 w f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => valuation_le_coordinate_bound w f (τ i)
  · refine Finset.sup_le fun i _ => ?_
    have := valuation_le_coordinate_bound w (f ∘ τ) (τ.symm i)
    simpa using this

theorem max_entry_eq_second_or_fourth {w : Valuation F Γ} {b : Fin 4 → F} (hei_103 : w (b 0) ≤ w (b 1))
    (h23 : w (b 2) ≤ w (b 3)) : n746359 w b = w (b 1) ∨ n746359 w b = w (b 3) := by
  obtain ⟨i, hi⟩ := max_value_attained w b
  match i, hi with
  | 0, hi => exact Or.inl (le_antisymm (hi.trans_le hei_103) (valuation_le_coordinate_bound w b 1))
  | 1, hi => exact Or.inl hi
  | 2, hi => exact Or.inr (le_antisymm (hi.trans_le h23) (valuation_le_coordinate_bound w b 3))
  | 3, hi => exact Or.inr hi

theorem log_derivative_inv_2 {g : F} (hg : g ≠ 0) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

structure Moc_101 (D : Derivation K F F) (w v : Valuation F Γ) (δ : F → F) (t : F)
    (u : Fin 4 → F) : Prop where
  loc : Loc D v δ t
  relation_term_family : ∀ g, eta_100 (v g) = 0
  filtered_prime_power_condition : sum_109 (v t) = 1
  tr : ∀ g ∈ valuation_set D δ u, sum_109 (w g) = sum_109 (v g) ∧ (w g ≤ 1 → v g ≤ 1)
  exists_bounded_analytic_order : ∀ c : K, sum_109 (w (algebraMap K F c)) = 0
  valuation_nat_eq_one_of_comap_eq : ∀ c : K, sum_109 (v (algebraMap K F c)) = 0
  valuation_seven_and_six_sevenths : w 7 = 1
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  is_term_eval_section : ∀ i, sum_109 (v (u i)) - sum_109 (n746359 v u) = 0 ∨ 7 ≤ sum_109 (v (u i)) - sum_109 (n746359 v u)

section
variable [CharZero F] {w v : Valuation F Γ} {δ : F → F} {t : F} {u : Fin 4 → F}

theorem Moc_101.period_uniformization_of_differential_term (E : Moc_101 D w v δ t u) {g : F} (hg : g ∈ differential_terms D δ u) : PeriodUniformization w v g :=
  (E.tr g (differential_terms_subset_valuation_set hg)).1

theorem Moc_101.symmetric_transform_components (E : Moc_101 D w v δ t u) (n : ℕ) : PeriodUniformization w v (n : F) := by
  have := PeriodUniformization.algebraic_relation_of_cofinite_specializations E.exists_bounded_analytic_order E.valuation_nat_eq_one_of_comap_eq (n : K); simpa using this

theorem Moc_101.valuation_aeval_le_pow (E : Moc_101 D w v δ t u) {x : F} (n : ℤ) :
    v x ≤ v t ^ n ↔ (x ≠ 0 → n ≤ sum_109 (v x)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [valuation_le_zpow_iff_order E.relation_term_family E.filtered_prime_power_condition hx]; exact ⟨fun h _ => h, fun h => h hx⟩

theorem Moc_101.order_nonneg_of_value_le_one_1 (E : Moc_101 D w v δ t u) {x : F} (h : v x ≤ 1) (hx : x ≠ 0) : 0 ≤ sum_109 (v x) :=
  (E.valuation_aeval_le_pow 0).1 (by rwa [zpow_zero]) hx

theorem Moc_101.neg_one_le_order_of_le_inv (E : Moc_101 D w v δ t u) {x : F} (h : v x ≤ (v t)⁻¹) (hx : x ≠ 0) :
    -1 ≤ sum_109 (v x) :=
  (E.valuation_aeval_le_pow (-1)).1 (by rwa [zpow_neg_one]) hx

theorem Moc_101.neg_two_le_order_of_inv_sq_bound (E : Moc_101 D w v δ t u) {x : F} (h : v x ≤ (v t ^ 2)⁻¹) (hx : x ≠ 0) :
    -2 ≤ sum_109 (v x) :=
  (E.valuation_aeval_le_pow (-2)).1 (by simpa [zpow_neg] using h) hx

theorem Moc_101.valuation_nat_cast_eq_one_of_ne_zero (E : Moc_101 D w v δ t u) {n : ℕ} (hn : n ≠ 0) : v (n : F) = 1 := by
  have ho : sum_109 (v (n : F)) = 0 := by have := E.valuation_nat_eq_one_of_comap_eq (n : K); simpa using this
  rw [valuation_eq_uniformizer_pow E.relation_term_family E.filtered_prime_power_condition (Nat.cast_ne_zero.2 hn), ho, zpow_zero]

theorem Moc_101.rank_preserving_evaluation_bound (E : Moc_101 D w v δ t u) {x y : F} (hx : x ∈ differential_terms D δ u) (hy : y ∈ differential_terms D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : sum_109 (v y) < sum_109 (v x)) : w x < w y := by
  by_contra hc
  simp only [not_lt] at hc
  have h1 : w (y / x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (localized_indicator_weight_sub_eq ((Valuation.ne_zero_iff w).2 hx0))]; exact hc
  have h2 := (E.tr _ (div_mem_valuation_set hy hx hx0)).2 h1
  have h3 := E.order_nonneg_of_value_le_one_1 h2 (div_ne_zero hy0 hx0)
  rw [invariant_sub v hy0 hx0] at h3
  omega

theorem Moc_101.order_ge_of_valuation_le (E : Moc_101 D w v δ t u) {x y : F} (hx : x ∈ differential_terms D δ u) (hy : y ∈ differential_terms D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : w x ≤ w y) : sum_109 (v y) ≤ sum_109 (v x) := by
  by_contra hc; simp only [not_le] at hc
  exact absurd h (not_le.2 (E.rank_preserving_evaluation_bound hy hx hy0 hx0 hc))

theorem Moc_101.sum_compl_coordinates_nonneg (E : Moc_101 D w v δ t u) {x : F} (hx : PeriodUniformization w v x)
    (h : x ≠ 0 → 0 ≤ sum_109 (v x)) : 0 ≤ sum_109 (w x) := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, sum_compl_eq_zero_of_nonneg]
  · rw [show sum_109 (w x) = sum_109 (v x) from hx]; exact h h0

theorem Moc_101.aeval_aeval_eq_zero_or_pow_mul_unit (E : Moc_101 D w v δ t u) {a c : F} (ha : PeriodUniformization w v a) (hc : PeriodUniformization w v c)
    (hac : PeriodUniformization w v (a + c)) (hlt : v a < v c) : w (a + c) = w c := by
  have ha' : sum_109 (w a) = sum_109 (v a) := ha
  have hc' : sum_109 (w c) = sum_109 (v c) := hc
  have h_le_8098 : sum_109 (w (a + c)) = sum_109 (v (a + c)) := hac
  by_cases ha0 : a = 0
  · rw [ha0, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hlt; exact not_lt_zero hlt
  have h_loc_16219 : v (a + c) = v c := Valuation.map_add_eq_of_lt_right v hlt
  have finite_criterion_of_specialization : sum_109 (v a) ≠ sum_109 (v c) := by
    intro h
    exact hlt.ne (lex_value_ext ((Valuation.ne_zero_iff v).2 ha0) ((Valuation.ne_zero_iff v).2 hc0)
      (by rw [E.relation_term_family, E.relation_term_family]) h)
  rcases lt_trichotomy (w a) (w c) with h | h | h
  · exact Valuation.map_add_eq_of_lt_right w h
  · exact absurd (by rw [← ha', ← hc', h]) finite_criterion_of_specialization
  · exfalso
    have h1 : w (a + c) = w a := Valuation.map_add_eq_of_lt_left w h
    apply finite_criterion_of_specialization
    rw [← ha', ← h1, h_le_8098, h_loc_16219]

theorem Moc_101.torsion_and_mass_bounds (E : Moc_101 D w v δ t u) (i : Fin 4) : sum_109 (n746359 v u) ≤ sum_109 (v (u i)) := by
  rcases E.is_term_eval_section i with h | h <;> omega

theorem Moc_101.exists_coordinate_attaining_order (E : Moc_101 D w v δ t u) : ∃ j, sum_109 (n746359 v u) = sum_109 (v (u j)) := by
  obtain ⟨j, hj⟩ := max_value_attained v u; exact ⟨j, by rw [hj]⟩

theorem permuted_entry_mem_differential_terms {δ : F → F} {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ) (i : Fin 4) :
    b i ∈ differential_terms D δ u := by
  rw [hb]; exact coordinate_mem_differential_terms (τ i)

theorem Moc_101.permuted_coordinate_valuation_gap (E : Moc_101 D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    (i : Fin 4) : b i ≠ 0 ∧ sum_109 (n746359 v u) ≤ sum_109 (v (b i)) ∧
      (sum_109 (v (b i)) - sum_109 (n746359 v u) = 0 ∨ 7 ≤ sum_109 (v (b i)) - sum_109 (n746359 v u)) := by
  subst hb; exact ⟨E.ne _, E.torsion_and_mass_bounds (τ i), E.is_term_eval_section (τ i)⟩

theorem Moc_101.maximal_coordinate_order (E : Moc_101 D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    {j : Fin 4} (hj : ∀ i, w (b i) ≤ w (b j)) : sum_109 (v (b j)) = sum_109 (n746359 v u) := by
  obtain ⟨k, hk⟩ := E.exists_coordinate_attaining_order
  have h1 : sum_109 (v (b j)) ≤ sum_109 (v (b (τ.symm k))) :=
    E.order_ge_of_valuation_le (permuted_entry_mem_differential_terms hb _) (permuted_entry_mem_differential_terms hb _) (E.permuted_coordinate_valuation_gap hb _).1 (E.permuted_coordinate_valuation_gap hb _).1 (hj _)
  have h2 : b (τ.symm k) = u k := by rw [hb]; simp
  rw [h2] at h1
  have := (E.permuted_coordinate_valuation_gap hb j).2.1
  omega

theorem valuation_automorphy_factor_le {v : Valuation F Γ} {δ : F → F} {t : F} (H : Loc D v δ t) (h2 : v (2 : F) = 1)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v (sec_103 D δ g h) ≤ (v t)⁻¹ := by
  have h_loc_4404 := (Valuation.ne_zero_iff v).2 hg
  have h_loc_18591 := (Valuation.ne_zero_iff v).2 hh
  have hnum : v (δ g * D h - δ h * D g) ≤ v g * v h * (v t)⁻¹ := by
    apply Valuation.map_sub_le
    · rw [map_mul]
      calc v (δ g) * v (D h) ≤ v g * (v h * (v t)⁻¹) := mul_le_mul' (H.δle g) (H.D1 h)
        _ = v g * v h * (v t)⁻¹ := (mul_assoc _ _ _).symm
    · rw [map_mul]
      calc v (δ h) * v (D g) ≤ v h * (v g * (v t)⁻¹) := mul_le_mul' (H.δle h) (H.D1 g)
        _ = v g * v h * (v t)⁻¹ := by rw [← mul_assoc, mul_comm (v h)]
  have hgh : v g * v h ≠ 0 := mul_ne_zero h_loc_4404 h_loc_18591
  simp only [sec_103, symbol, map_div₀, map_mul, h2, div_one]
  calc v (δ g * D h - δ h * D g) / (v g * v h) ≤ v g * v h * (v t)⁻¹ / (v g * v h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hnum le_rfl
    _ = (v t)⁻¹ := by rw [mul_comm (v g * v h), mul_div_assoc, div_self hgh, mul_one]

theorem Moc_101.local_order_zero_estimate (E : Moc_101 D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (hei_103 : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = n746359 w b) (hH : GradedOperatorExpansion D w δ b Θ)
    (hΘ : Θ ≠ 0) (h_loc_6292 : sum_109 Θ = 0) (hL : w (lam D b) = L) (h_loc_6854 : sum_109 L = 0) (h_lt_325 : L ≠ 0) :
    sum_109 (v (b 1)) = sum_109 (v (b 3)) := by
  have variable_degree_and_coeff_sum_le : ∀ i, b i ∈ differential_terms D δ u := permuted_entry_mem_differential_terms hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.permuted_coordinate_valuation_gap hb i).1
  have trace_ratio_eq : ∀ i, PeriodUniformization w v (b i) := fun i => E.period_uniformization_of_differential_term (variable_degree_and_coeff_sum_le i)
  have h_loc_12458 : sum_109 (v (b 3)) = sum_109 (n746359 v u) := E.maximal_coordinate_order hb (j := 3) (fun i => h3 ▸ valuation_le_coordinate_bound w b i)
  have h13 : sum_109 (v (b 3)) ≤ sum_109 (v (b 1)) :=
    E.order_ge_of_valuation_le (variable_degree_and_coeff_sum_le 1) (variable_degree_and_coeff_sum_le 3) (bne 1) (bne 3) (h3 ▸ valuation_le_coordinate_bound w b 1)
  have hlo_156 : sum_109 (v (b 1)) ≤ sum_109 (v (b 0)) := E.order_ge_of_valuation_le (variable_degree_and_coeff_sum_le 0) (variable_degree_and_coeff_sum_le 1) (bne 0) (bne 1) hei_103
  have hk := (E.permuted_coordinate_valuation_gap hb 1).2.2
  have h_lt_155 : sum_109 (w (b 1 / b 3)) = sum_109 (v (b 1 / b 3)) := (trace_ratio_eq 1).hol_100 (trace_ratio_eq 3)
  have tendsto_coeff_sum_smul : sum_109 (w (lam D b)) = sum_109 (v (lam D b)) := by
    have : PeriodUniformization w v (lam D b) := by rw [hb]; exact E.period_uniformization_of_differential_term (log_deriv_ratio_mem_terms (τ 1) (τ 3))
    exact this
  have hlo_200 : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact h_lt_325 hL.symm
  have hlo : sum_109 (v (lam D b)) = 0 := by rw [← tendsto_coeff_sum_smul, hL, h_loc_6854]
  have h_le_7922 : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (bne 1) (bne 3))
  have hlast := (hH h3).2.2.2.2
  split_ifs at hlast with hA
  · have h_loc_24386 : b 1 * distinguished_field_element_5 D δ b / lam D b ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow two_ne_zero] at hlast
      exact mul_ne_zero hΘ h_le_7922 hlast.symm
    have tX : sum_109 (w (b 1 * distinguished_field_element_5 D δ b / lam D b)) = sum_109 (v (b 1 * distinguished_field_element_5 D δ b / lam D b)) := by
      have : PeriodUniformization w v (distinguished_field_element_5 D δ b) := by rw [hb]; exact E.period_uniformization_of_differential_term (permuted_element_mem_differential_terms τ)
      have : PeriodUniformization w v (lam D b) := tendsto_coeff_sum_smul
      exact ((trace_ratio_eq 1).mul ‹PeriodUniformization w v (distinguished_field_element_5 D δ b)›).hol_100 this
    have he := congrArg sum_109 hlast
    rw [sum_compl_coordinates_pow, mul_103 hΘ h_le_7922, h_loc_6292, h_lt_155, tX, invariant_sub v (bne 1) (bne 3)] at he
    have hs0 : b 0 + b 1 ≠ 0 := by rw [hb]; exact E.off _ _ (by simp)
    have hne_106 : b 1 / b 3 ≠ 0 := div_ne_zero (bne 1) (bne 3)
    have h_ne_zero_173 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 (bne 3)
    have hXe : b 1 * distinguished_field_element_5 D δ b / lam D b =
        (b 0 + b 1) * sec_103 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) / (b 3 * lam D b) := by
      have := bne 1; have := bne 3
      simp only [distinguished_field_element_5]; field_simp
    have hj0 : sec_103 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) ≠ 0 := by
      intro h0; apply h_loc_24386; rw [hXe, h0]; ring
    have h_loc_6251 := E.neg_one_le_order_of_le_inv (valuation_automorphy_factor_le E.loc (by simpa using E.valuation_nat_cast_eq_one_of_ne_zero (n := 2) (by norm_num)) hne_106 h_ne_zero_173) hj0
    have qua_113 : sum_109 (v (b 1)) ≤ sum_109 (v (b 0 + b 1)) := by
      refine (E.valuation_aeval_le_pow _).1 ?_ hs0
      apply Valuation.map_add_le
      · exact (E.valuation_aeval_le_pow _).2 (fun _ => hlo_156)
      · exact (E.valuation_aeval_le_pow _).2 (fun _ => le_refl _)
    rw [hXe, invariant_sub v (mul_ne_zero hs0 hj0) (mul_ne_zero (bne 3) hlo_200), local_order_mul v hs0 hj0,
      local_order_mul v (bne 3) hlo_200, hlo] at he
    omega
  · have he := congrArg sum_109 hlast
    rw [h_lt_155, h_loc_6292, invariant_sub v (bne 1) (bne 3)] at he
    omega

theorem Moc_101.equal_pair_sum_cancellation (E : Moc_101 D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (hei_103 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (hS : w (b 0 + b 1) < n746359 w b) (hsum : w (b 2 + b 3) = w (b 0 + b 1))
    (hH : GradedOperatorExpansion D w δ b Θ) (h_le_7456 : GradedOperatorExpansion D w δ (exi_116 b) Θ) (hΘ : Θ ≠ 0) (h_loc_6292 : sum_109 Θ = 0)
    (hL : w (lam D b) = L) (hL' : w (lam D (exi_116 b)) = L) (h_lt_325 : L ≠ 0) (h_loc_6854 : sum_109 L = 0) :
    sum_109 (w (b 1 / b 3)) = 0 ∧ 0 ≤ sum_109 (distinguished_value_2 D w δ b) ∧
    (8 ∣ sum_109 (w (b 0 / b 1)) → 0 ≤ sum_109 (w (b 0 / b 1 * is_term_binary_apply D b ^ 8)) ∧
      0 ≤ sum_109 (w (b 0 / b 1 * eval_to_adjoin D δ b ^ 8))) ∧
    (w (b 0) < w (b 1) → w (b 2) = w (b 3)) ∧
    (w (b 2) = w (b 3) → 0 ≤ sum_109 (four_tuple_coordinates D w b)) ∧
    (sum_109 (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (distinguished_value_2 D w δ b ≠ 0 → sum_109 (distinguished_value_2 D w δ b) = 0 → sum_109 (w (b 0 / b 1)) = 8 ∧
        distinguished_value_2 D w δ b = w (b 0 * b 1 * (is_term_binary_apply D b * eval_to_adjoin D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        four_tuple_coordinates D w b = w (b 0 * b 1 * (is_term_binary_apply D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (four_tuple_coordinates D w b ≠ 0 → sum_109 (four_tuple_coordinates D w b) = 0 → sum_109 (w (b 0 / b 1)) = 8 ∧
        four_tuple_coordinates D w b = w (b 0 * b 1 * (is_term_binary_apply D b ^ 2 / 8) ^ 4 / b 3 ^ 2))) := by
  have variable_degree_and_coeff_sum_le : ∀ i, b i ∈ differential_terms D δ u := permuted_entry_mem_differential_terms hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.permuted_coordinate_valuation_gap hb i).1
  have trace_ratio_eq : ∀ i, PeriodUniformization w v (b i) := fun i => E.period_uniformization_of_differential_term (variable_degree_and_coeff_sum_le i)
  have hA : sum_109 (v (b 1)) = sum_109 (v (b 3)) := by
    rcases max_entry_eq_second_or_fourth hei_103 h23 with h | h
    · have hb' : exi_116 b = u ∘ ⇑(τ * isa_101) := by rw [hb, reindex_comp_perm]
      have hn : n746359 w (exi_116 b) = n746359 w b := by rw [pair_swap_eq_comp_swaps, quadruple_norm_perm]
      have h' := E.local_order_zero_estimate (τ * isa_101) hb' (L := L)  (Θ := Θ) h23 (by rw [hn]; exact h.symm) h_le_7456 hΘ
        h_loc_6292 hL' h_loc_6854 h_lt_325
      exact h'.symm
    · exact E.local_order_zero_estimate τ hb hei_103 h.symm hH hΘ h_loc_6292 hL h_loc_6854 h_lt_325
  have h_loc_17953 : sum_109 (v (b 1)) = sum_109 (n746359 v u) := by
    rcases max_entry_eq_second_or_fourth hei_103 h23 with h | h
    · exact E.maximal_coordinate_order hb (j := 1) (fun i => h ▸ valuation_le_coordinate_bound w b i)
    · rw [hA]; exact E.maximal_coordinate_order hb (j := 3) (fun i => h ▸ valuation_le_coordinate_bound w b i)
  have h_loc_12458 : sum_109 (v (b 3)) = sum_109 (n746359 v u) := by rw [← hA]; exact h_loc_17953
  have hlo_156 : sum_109 (v (b 1)) ≤ sum_109 (v (b 0)) := E.order_ge_of_valuation_le (variable_degree_and_coeff_sum_le 0) (variable_degree_and_coeff_sum_le 1) (bne 0) (bne 1) hei_103
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = sum_109 (v (b 0)) - sum_109 (n746359 v u) :=
    ⟨(sum_109 (v (b 0)) - sum_109 (n746359 v u)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h_le_2842 : m = 0 ∨ 7 ≤ m := by have := (E.permuted_coordinate_valuation_gap hb 0).2.2; omega
  have hom : sum_109 (v (b 0 / b 1)) = m := by rw [invariant_sub v (bne 0) (bne 1), h_loc_17953, hm]
  have h_lt_729 : sum_109 (w (b 0 / b 1)) = m := by
    have : sum_109 (w (b 0 / b 1)) = sum_109 (v (b 0 / b 1)) := (trace_ratio_eq 0).hol_100 (trace_ratio_eq 1)
    rw [this, hom]
  have hvm : v (b 0 / b 1) = v t ^ m := by
    rw [valuation_eq_uniformizer_pow E.relation_term_family E.filtered_prime_power_condition (div_ne_zero (bne 0) (bne 1)), hom, zpow_natCast]
  have h_loc_20928 : v (b 1 / b 3) = 1 := by
    rw [valuation_eq_uniformizer_pow E.relation_term_family E.filtered_prime_power_condition (div_ne_zero (bne 1) (bne 3)), invariant_sub v (bne 1) (bne 3), hA, sub_self,
      zpow_zero]
  have LocalModelCompatibility : PeriodUniformization w v (lam D b) := by rw [hb]; exact E.period_uniformization_of_differential_term (log_deriv_ratio_mem_terms (τ 1) (τ 3))
  have hlo_200 : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact h_lt_325 hL.symm
  have h_ne_zero_17 : v (lam D b) = 1 := by
    rw [valuation_eq_uniformizer_pow E.relation_term_family E.filtered_prime_power_condition hlo_200, ← show sum_109 (w (lam D b)) = sum_109 (v (lam D b)) from LocalModelCompatibility, hL, h_loc_6854,
      zpow_zero]
  obtain ⟨h_arg_12261, h_arg_1579, h_arg_1786, h_arg_8008, exists_preimage_of_mem_degree_zero, fin_100⟩ := local_valuation_bounds E.loc b bne m hvm h_loc_20928 h_ne_zero_17
  have h_loc_22548 : PeriodUniformization w v (is_term_binary_apply D b) := by
    rw [hb]; exact (E.period_uniformization_of_differential_term (log_deriv_ratio_mem_terms (τ 0) (τ 1))).hol_100 (E.period_uniformization_of_differential_term (log_deriv_ratio_mem_terms (τ 1) (τ 3)))
  have h_loc_16979 : PeriodUniformization w v (eval_to_adjoin D δ b) := by rw [hb]; exact E.period_uniformization_of_differential_term (permuted_eval_mem_differential_terms τ)
  have h_loc_4739 : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → PeriodUniformization w v (local_parameter D b c) := by
    intro c hc; rw [hb]; exact E.period_uniformization_of_differential_term (local_parameter_mem_differential_terms τ hc)
  have h_loc_6783 : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → PeriodUniformization w v (derivation_expansion_with_integral_remainder D δ b c) := by
    intro c hc; rw [hb]; exact E.period_uniformization_of_differential_term (expansion_mem_differential_terms τ hc)
  have h_loc_3030 : v (1 / 7 : F) = 1 := by
    rw [map_div₀, map_one, show (7 : F) = ((7 : ℕ) : F) by norm_num, E.valuation_nat_cast_eq_one_of_ne_zero (by norm_num), div_one]
  have hv1 : v (1 : F) ≤ 1 := le_of_eq (map_one v)
  have height_cons_one_le_sum : v (0 : F) ≤ 1 := by rw [map_zero]; exact zero_le'
  have hlt : 0 < m → w (b 0) < w (b 1) := fun h =>
    E.rank_preserving_evaluation_bound (variable_degree_and_coeff_sum_le 0) (variable_degree_and_coeff_sum_le 1) (bne 0) (bne 1) (by omega)
  have h_loc_777 : m = 7 → v (local_parameter D b (1 / 7)) ≤ (v t)⁻¹ := by
    intro h7; have := fin_100 (by omega); subst h7; simpa [one_div] using this
  have h_loc_17939 : m = 8 → v (local_parameter D b (1 / 8)) ≤ (v t)⁻¹ := by
    intro h_loc_9582; have := fin_100 (by omega); subst h_loc_9582; simpa [one_div] using this
  have h_ne_zero_138 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 E.loc.t0
  have hπ : (v t)⁻¹ ≤ (v t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (localized_indicator_weight_sub_eq h_ne_zero_138) (localized_indicator_weight_sub_eq (pow_ne_zero 2 h_ne_zero_138))]
    calc v t ^ 2 = v t * v t := sq _
      _ ≤ v t * 1 := mul_le_mul' le_rfl E.loc.lt.le
      _ = v t := mul_one _
  have h_lt_814 : v t ^ (-1 : ℤ) < v t ^ (-2 : ℤ) :=
    zpow_lt_zpow_right_of_lt_one₀ (localized_indicator_weight_sub_eq h_ne_zero_138) E.loc.lt (by norm_num)
  have h_le_4486 : v (1 / 8 : F) = 1 := by
    rw [map_div₀, map_one, show (8 : F) = ((8 : ℕ) : F) by norm_num, E.valuation_nat_cast_eq_one_of_ne_zero (by norm_num), div_one]
  have h_loc_3436 : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (bne i)
  have h_loc_17355 : PeriodUniformization w v (56 : F) := by simpa using E.symmetric_transform_components 56
  have h_loc_20236 : PeriodUniformization w v (28 : F) := by simpa using E.symmetric_transform_components 28
  have h_loc_16447 : sum_109 (v (56 : F)) = 0 := by
    rw [show (56 : F) = ((56 : ℕ) : F) by norm_num, E.valuation_nat_cast_eq_one_of_ne_zero (by norm_num), order_one_of_is_big_o]
  have h_le_5492 : sum_109 (v (28 : F)) = 0 := by
    rw [show (28 : F) = ((28 : ℕ) : F) by norm_num, E.valuation_nat_cast_eq_one_of_ne_zero (by norm_num), order_one_of_is_big_o]
  have Ha : sum_109 (w (b 1 / b 3)) = 0 := by
    rw [show sum_109 (w (b 1 / b 3)) = sum_109 (v (b 1 / b 3)) from (trace_ratio_eq 1).hol_100 (trace_ratio_eq 3),
      invariant_sub v (bne 1) (bne 3), hA, sub_self]
  have h_lt_1236 : w (b 0) < w (b 1) → n746359 w b = w (b 3) ∧ w (b 2) = w (b 3) := by
    intro h
    have e1 : w (b 0 + b 1) = w (b 1) := Valuation.map_add_eq_of_lt_right w h
    have hn : n746359 w b = w (b 3) := by
      rcases max_entry_eq_second_or_fourth hei_103 h23 with h' | h'
      · rw [e1, h'] at hS; exact absurd hS (lt_irrefl _)
      · exact h'
    refine ⟨hn, ?_⟩
    by_contra eva_108
    have h2 : w (b 2) < w (b 3) := lt_of_le_of_ne h23 eva_108
    have e2 : w (b 2 + b 3) = w (b 3) := Valuation.map_add_eq_of_lt_right w h2
    rw [e2, e1] at hsum
    rw [e1, hn, hsum] at hS
    exact lt_irrefl _ hS
  have h_le_6407 : 0 ≤ sum_109 (distinguished_value_2 D w δ b) := by
    obtain ⟨j, hj, h_le_7255⟩ : ∃ j, n746359 w b = w (b j) ∧ sum_109 (v (b j)) = sum_109 (n746359 v u) := by
      rcases max_entry_eq_second_or_fourth hei_103 h23 with h | h
      · exact ⟨1, h, h_loc_17953⟩
      · exact ⟨3, h, h_loc_12458⟩
    have key : ∀ c : F, (c = 0 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ sum_109 (w (b 0 * b 1 * derivation_expansion_with_integral_remainder D δ b c ^ 4) / n746359 w b ^ 2) := by
      intro c hc commute_adjoin_of_commute_pow
      rw [hj, ← map_pow, ← map_div₀]
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact height_cons_one_le_sum; exact h_loc_3030.le
      have relation_witness_compatible : PeriodUniformization w v (derivation_expansion_with_integral_remainder D δ b c) := h_loc_6783 c (by rcases hc with rfl | rfl <;> simp)
      apply E.sum_compl_coordinates_nonneg ((((trace_ratio_eq 0).mul (trace_ratio_eq 1)).mul (relation_witness_compatible.pow 4)).hol_100 ((trace_ratio_eq j).pow 2))
      intro hx
      have hy0 : derivation_expansion_with_integral_remainder D δ b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [invariant_sub v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0))
        (pow_ne_zero _ (bne j)), local_order_mul v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0),
        local_order_mul v (bne 0) (bne 1), local_weight_of_prime_power, local_weight_of_prime_power, h_le_7255, h_loc_17953]
      rcases h_le_2842 with h0 | h7
      · have := E.order_nonneg_of_value_le_one_1 ((exists_preimage_of_mem_degree_zero h0).2.2 c hvc).2 hy0
        push_cast; omega
      · by_cases h_loc_14839 : m = 7
        · have h_le_6282 := commute_adjoin_of_commute_pow (by omega); subst h_le_6282
          have h2 : v (derivation_expansion_with_integral_remainder D δ b (1 / 7)) ≤ (v t)⁻¹ :=
            (h_arg_8008 (1 / 7) h_loc_3030.le).trans (max_le (h_loc_777 h_loc_14839) le_rfl)
          have := E.neg_one_le_order_of_le_inv h2 hy0
          push_cast; omega
        · have h2 : v (derivation_expansion_with_integral_remainder D δ b c) ≤ (v t ^ 2)⁻¹ := (h_arg_8008 c hvc).trans (max_le (h_arg_1786 c hvc) hπ)
          have := E.neg_two_le_order_of_inv_sq_bound h2 hy0
          push_cast; omega
    unfold distinguished_value_2
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have Hc : 8 ∣ sum_109 (w (b 0 / b 1)) → 0 ≤ sum_109 (w (b 0 / b 1 * is_term_binary_apply D b ^ 8)) ∧
      0 ≤ sum_109 (w (b 0 / b 1 * eval_to_adjoin D δ b ^ 8)) := by
    intro h_loc_9582
    rw [h_lt_729] at h_loc_9582
    have h_loc_17294 : m = 0 ∨ 8 ≤ m := by omega
    constructor
    · apply E.sum_compl_coordinates_nonneg (((trace_ratio_eq 0).hol_100 (trace_ratio_eq 1)).mul (h_loc_22548.pow 8))
      intro hx
      have h0 : is_term_binary_apply D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [local_order_mul v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), local_weight_of_prime_power, hom]
      rcases h_loc_17294 with h | h
      · have := E.order_nonneg_of_value_le_one_1 (exists_preimage_of_mem_degree_zero h).1 h0; push_cast; omega
      · have := E.neg_one_le_order_of_le_inv h_arg_12261 h0; push_cast; omega
    · apply E.sum_compl_coordinates_nonneg (((trace_ratio_eq 0).hol_100 (trace_ratio_eq 1)).mul (h_loc_16979.pow 8))
      intro hx
      have h0 : eval_to_adjoin D δ b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [local_order_mul v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), local_weight_of_prime_power, hom]
      rcases h_loc_17294 with h | h
      · have := E.order_nonneg_of_value_le_one_1 (exists_preimage_of_mem_degree_zero h).2.1 h0; push_cast; omega
      · have := E.neg_one_le_order_of_le_inv h_arg_1579 h0; push_cast; omega
  have BoundedAlgebraicInteger : w (b 2) = w (b 3) → 0 ≤ sum_109 (four_tuple_coordinates D w b) := by
    intro h_loc_23291
    have h2n : sum_109 (v (b 2)) = sum_109 (n746359 v u) := by
      have := congrArg sum_109 h_loc_23291
      rw [show sum_109 (w (b 2)) = sum_109 (v (b 2)) from trace_ratio_eq 2,
        show sum_109 (w (b 3)) = sum_109 (v (b 3)) from trace_ratio_eq 3] at this
      omega
    have key : ∀ c : F, (c = 1 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ sum_109 (w (b 0 * b 1 * b 3 * local_parameter D b c ^ 4 / b 2 ^ 3)) := by
      intro c hc commute_adjoin_of_commute_pow
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact hv1; exact h_loc_3030.le
      have relation_witness_compatible : PeriodUniformization w v (local_parameter D b c) := h_loc_4739 c (by rcases hc with rfl | rfl <;> simp)
      apply E.sum_compl_coordinates_nonneg (((((trace_ratio_eq 0).mul (trace_ratio_eq 1)).mul (trace_ratio_eq 3)).mul (relation_witness_compatible.pow 4)).hol_100 ((trace_ratio_eq 2).pow 3))
      intro hx
      have h_loc_8439 : local_parameter D b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      have h_ne_zero_399 := mul_ne_zero (bne 0) (bne 1)
      have h_loc_14982 := mul_ne_zero h_ne_zero_399 (bne 3)
      rw [invariant_sub v (mul_ne_zero h_loc_14982 (pow_ne_zero _ h_loc_8439)) (pow_ne_zero _ (bne 2)),
        local_order_mul v h_loc_14982 (pow_ne_zero _ h_loc_8439), local_order_mul v h_ne_zero_399 (bne 3), local_order_mul v (bne 0) (bne 1),
        local_weight_of_prime_power, local_weight_of_prime_power, h_loc_17953, h_loc_12458, h2n]
      rcases h_le_2842 with h0 | h7
      · have := E.order_nonneg_of_value_le_one_1 ((exists_preimage_of_mem_degree_zero h0).2.2 c hvc).1 h_loc_8439
        push_cast; omega
      · by_cases h_loc_14839 : m = 7
        · have h_le_6282 := commute_adjoin_of_commute_pow (by omega); subst h_le_6282
          have := E.neg_one_le_order_of_le_inv (h_loc_777 h_loc_14839) h_loc_8439
          push_cast; omega
        · have := E.neg_two_le_order_of_inv_sq_bound (h_arg_1786 c hvc) h_loc_8439
          push_cast; omega
    unfold four_tuple_coordinates
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have centralizes_rational_vector : sum_109 (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (distinguished_value_2 D w δ b ≠ 0 → sum_109 (distinguished_value_2 D w δ b) = 0 → sum_109 (w (b 0 / b 1)) = 8 ∧
        distinguished_value_2 D w δ b = w (b 0 * b 1 * (is_term_binary_apply D b * eval_to_adjoin D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        four_tuple_coordinates D w b = w (b 0 * b 1 * (is_term_binary_apply D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (four_tuple_coordinates D w b ≠ 0 → sum_109 (four_tuple_coordinates D w b) = 0 → sum_109 (w (b 0 / b 1)) = 8 ∧
        four_tuple_coordinates D w b = w (b 0 * b 1 * (is_term_binary_apply D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) := by
    intro h_ne_zero_207
    rw [h_lt_729] at h_ne_zero_207 ⊢
    have mpos : 0 < m := by omega
    have h_loc_9788 := hlt mpos
    obtain ⟨hn3, h_loc_23291⟩ := h_lt_1236 h_loc_9788
    have h2n : sum_109 (v (b 2)) = sum_109 (n746359 v u) := by
      have := congrArg sum_109 h_loc_23291
      rw [show sum_109 (w (b 2)) = sum_109 (v (b 2)) from trace_ratio_eq 2,
        show sum_109 (w (b 3)) = sum_109 (v (b 3)) from trace_ratio_eq 3] at this
      omega
    have specialize_coefficients : distinguished_value_2 D w δ b = w (b 0 * b 1 * derivation_expansion_with_integral_remainder D δ b (1 / 7) ^ 4 / b 3 ^ 2) := by
      unfold distinguished_value_2; rw [if_pos h_loc_9788, hn3, ← map_pow, ← map_div₀]
    have specialize_integer_variables : four_tuple_coordinates D w b = w (b 0 * b 1 * b 3 * local_parameter D b (1 / 7) ^ 4 / b 2 ^ 3) := by
      unfold four_tuple_coordinates; rw [if_pos h_loc_9788]
    have h_loc_17427 : local_parameter D b (1 / 7) = local_parameter D b (1 / 8) + is_term_binary_apply D b ^ 2 / 56 := by unfold local_parameter; ring
    have h_loc_8544 : derivation_expansion_with_integral_remainder D δ b (1 / 7) = derivation_expansion_with_integral_remainder D δ b (1 / 8) + is_term_binary_apply D b * eval_to_adjoin D δ b / 28 := by
      unfold derivation_expansion_with_integral_remainder; ring
    have h_loc_18516 := h_loc_4739 (1 / 7) (by simp)
    have h_loc_4618 := h_loc_4739 (1 / 8) (by simp)
    have h_loc_21918 := h_loc_6783 (1 / 7) (by simp)
    have h_loc_13476 := h_loc_6783 (1 / 8) (by simp)
    have h_loc_14751 : PeriodUniformization w v (is_term_binary_apply D b ^ 2 / 56) := (h_loc_22548.pow 2).hol_100 h_loc_17355
    have h_loc_13109 : PeriodUniformization w v (is_term_binary_apply D b * eval_to_adjoin D δ b / 28) := (h_loc_22548.mul h_loc_16979).hol_100 h_loc_20236
    have dom : ∀ x : F, v x ≤ (v t)⁻¹ → ∀ y : F, y ≠ 0 → sum_109 (v y) = -2 → v x < v y := by
      intro x hx y hy hyo
      rw [valuation_eq_uniformizer_pow E.relation_term_family E.filtered_prime_power_condition hy, hyo]
      exact lt_of_le_of_lt (by rwa [zpow_neg_one]) h_lt_814
    have h_loc_23487 : m = 8 → is_term_binary_apply D b ≠ 0 → sum_109 (v (is_term_binary_apply D b)) = -1 →
        four_tuple_coordinates D w b = w (b 0 * b 1 * (is_term_binary_apply D b ^ 2 / 8) ^ 4 / b 3 ^ 2) := by
      intro h_loc_9582 exc_101 hto
      have hy : is_term_binary_apply D b ^ 2 / 56 ≠ 0 := div_ne_zero (pow_ne_zero _ exc_101) (by norm_num)
      have hyo : sum_109 (v (is_term_binary_apply D b ^ 2 / 56)) = -2 := by
        rw [invariant_sub v (pow_ne_zero _ exc_101) (by norm_num), local_weight_of_prime_power, hto, h_loc_16447]; norm_num
      have hW : w (local_parameter D b (1 / 7)) = w (is_term_binary_apply D b ^ 2 / 56) := by
        rw [h_loc_17427]
        exact E.aeval_aeval_eq_zero_or_pow_mul_unit h_loc_4618 h_loc_14751 (by rw [← h_loc_17427]; exact h_loc_18516) (dom _ (h_loc_17939 h_loc_9582) _ hy hyo)
      have e1 : b 0 * b 1 * b 3 * local_parameter D b (1 / 7) ^ 4 / b 2 ^ 3 =
          b 0 * b 1 / b 3 ^ 2 * (b 3 / b 2) ^ 3 * local_parameter D b (1 / 7) ^ 4 := by
        have := bne 2; have := bne 3; field_simp
      have e2 : b 0 * b 1 * (is_term_binary_apply D b ^ 2 / 8) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (is_term_binary_apply D b ^ 2 / 56 * 7) ^ 4 := by ring
      have h32 : w (b 3 / b 2) = 1 := by rw [map_div₀, h_loc_23291, div_self (h_loc_3436 3)]
      rw [specialize_integer_variables, e1, e2]
      simp only [map_mul, map_pow]
      rw [hW, h32, E.valuation_seven_and_six_sevenths]
      simp only [one_pow, mul_one]
    refine ⟨h_loc_9788, ?_, ?_⟩
    · intro hy0 hyo
      have h_ne_zero_551 : derivation_expansion_with_integral_remainder D δ b (1 / 7) ≠ 0 := by intro h0; apply hy0; rw [specialize_coefficients, h0]; simp
      have h_loc_22933 : (m : ℤ) + 4 * sum_109 (v (derivation_expansion_with_integral_remainder D δ b (1 / 7))) = 0 := by
        rw [specialize_coefficients, show sum_109 (w (b 0 * b 1 * derivation_expansion_with_integral_remainder D δ b (1 / 7) ^ 4 / b 3 ^ 2)) =
          sum_109 (v (b 0 * b 1 * derivation_expansion_with_integral_remainder D δ b (1 / 7) ^ 4 / b 3 ^ 2)) from
          (((trace_ratio_eq 0).mul (trace_ratio_eq 1)).mul (h_loc_21918.pow 4)).hol_100 ((trace_ratio_eq 3).pow 2)] at hyo
        rw [invariant_sub v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h_ne_zero_551))
          (pow_ne_zero _ (bne 3)), local_order_mul v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h_ne_zero_551),
          local_order_mul v (bne 0) (bne 1), local_weight_of_prime_power, local_weight_of_prime_power, h_loc_17953, h_loc_12458] at hyo
        push_cast at hyo; omega
      have hy2 := E.neg_two_le_order_of_inv_sq_bound ((h_arg_8008 _ h_loc_3030.le).trans (max_le (h_arg_1786 _ h_loc_3030.le) hπ)) h_ne_zero_551
      have h_le_4173 : m = 7 → -1 ≤ sum_109 (v (derivation_expansion_with_integral_remainder D δ b (1 / 7))) := fun h7 =>
        E.neg_one_le_order_of_le_inv ((h_arg_8008 _ h_loc_3030.le).trans (max_le (h_loc_777 h7) le_rfl)) h_ne_zero_551
      have h_loc_17294 : m = 8 := by
        by_cases h7 : m = 7
        · have := h_le_4173 h7; omega
        · omega
      have h_loc_22537 : sum_109 (v (derivation_expansion_with_integral_remainder D δ b (1 / 7))) = -2 := by omega
      have h_loc_16076 : v (derivation_expansion_with_integral_remainder D δ b (1 / 8)) ≤ (v t)⁻¹ :=
        (h_arg_8008 _ h_le_4486.le).trans (max_le (h_loc_17939 h_loc_17294) le_rfl)
      have h_loc_5593 : v (derivation_expansion_with_integral_remainder D δ b (1 / 7)) = v t ^ (-2 : ℤ) := by
        rw [valuation_eq_uniformizer_pow E.relation_term_family E.filtered_prime_power_condition h_ne_zero_551, h_loc_22537]
      have h_lt_193 : v (derivation_expansion_with_integral_remainder D δ b (1 / 8)) < v (derivation_expansion_with_integral_remainder D δ b (1 / 7)) := by
        rw [h_loc_5593]; exact lt_of_le_of_lt (by rwa [zpow_neg_one]) h_lt_814
      have integral_polynomial_relation_holds : v (is_term_binary_apply D b * eval_to_adjoin D δ b / 28) = v (derivation_expansion_with_integral_remainder D δ b (1 / 7)) := by
        have : is_term_binary_apply D b * eval_to_adjoin D δ b / 28 = derivation_expansion_with_integral_remainder D δ b (1 / 7) - derivation_expansion_with_integral_remainder D δ b (1 / 8) := by
          rw [h_loc_8544]; ring
        rw [this, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right v h_lt_193]
      have h_ne_56 : is_term_binary_apply D b * eval_to_adjoin D δ b / 28 ≠ 0 := by
        intro h0; rw [h0, map_zero] at integral_polynomial_relation_holds; exact h_ne_zero_551 ((Valuation.zero_iff v).1 integral_polynomial_relation_holds.symm)
      have exc_101 : is_term_binary_apply D b ≠ 0 := by intro h0; apply h_ne_56; rw [h0]; ring
      have hj0 : eval_to_adjoin D δ b ≠ 0 := by intro h0; apply h_ne_56; rw [h0]; ring
      have h_loc_17358 : sum_109 (v (is_term_binary_apply D b)) + sum_109 (v (eval_to_adjoin D δ b)) = -2 := by
        have := congrArg sum_109 integral_polynomial_relation_holds
        rw [invariant_sub v (mul_ne_zero exc_101 hj0) (by norm_num), local_order_mul v exc_101 hj0, h_le_5492, h_loc_22537] at this
        omega
      have hto := E.neg_one_le_order_of_le_inv h_arg_12261 exc_101
      have h_le_7255 := E.neg_one_le_order_of_le_inv h_arg_1579 hj0
      have hW : w (derivation_expansion_with_integral_remainder D δ b (1 / 7)) = w (is_term_binary_apply D b * eval_to_adjoin D δ b / 28) := by
        rw [h_loc_8544]
        exact E.aeval_aeval_eq_zero_or_pow_mul_unit h_loc_13476 h_loc_13109 (by rw [← h_loc_8544]; exact h_loc_21918) (by rw [integral_polynomial_relation_holds]; exact h_lt_193)
      refine ⟨by omega, ?_, h_loc_23487 h_loc_17294 exc_101 (by omega)⟩
      have spe_100 : b 0 * b 1 * derivation_expansion_with_integral_remainder D δ b (1 / 7) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * derivation_expansion_with_integral_remainder D δ b (1 / 7) ^ 4 := by ring
      have finite_prime_condition_of_max_valuation_diff : b 0 * b 1 * (is_term_binary_apply D b * eval_to_adjoin D δ b / 4) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (is_term_binary_apply D b * eval_to_adjoin D δ b / 28 * 7) ^ 4 := by ring
      rw [specialize_coefficients, spe_100, finite_prime_condition_of_max_valuation_diff]
      simp only [map_mul, map_pow]
      rw [hW, E.valuation_seven_and_six_sevenths]
      simp only [mul_one]
    · intro h_loc_8439 h_ne_208
      have h_ne_zero_1266 : local_parameter D b (1 / 7) ≠ 0 := by intro h0; apply h_loc_8439; rw [specialize_integer_variables, h0]; simp
      have h_ne_zero_399 := mul_ne_zero (bne 0) (bne 1)
      have h_loc_14982 := mul_ne_zero h_ne_zero_399 (bne 3)
      have h_loc_22933 : (m : ℤ) + 4 * sum_109 (v (local_parameter D b (1 / 7))) = 0 := by
        rw [specialize_integer_variables, show sum_109 (w (b 0 * b 1 * b 3 * local_parameter D b (1 / 7) ^ 4 / b 2 ^ 3)) =
          sum_109 (v (b 0 * b 1 * b 3 * local_parameter D b (1 / 7) ^ 4 / b 2 ^ 3)) from
          ((((trace_ratio_eq 0).mul (trace_ratio_eq 1)).mul (trace_ratio_eq 3)).mul (h_loc_18516.pow 4)).hol_100 ((trace_ratio_eq 2).pow 3)] at h_ne_208
        rw [invariant_sub v (mul_ne_zero h_loc_14982 (pow_ne_zero _ h_ne_zero_1266)) (pow_ne_zero _ (bne 2)),
          local_order_mul v h_loc_14982 (pow_ne_zero _ h_ne_zero_1266), local_order_mul v h_ne_zero_399 (bne 3), local_order_mul v (bne 0) (bne 1),
          local_weight_of_prime_power, local_weight_of_prime_power, h_loc_17953, h_loc_12458, h2n] at h_ne_208
        push_cast at h_ne_208; omega
      have hz2 := E.neg_two_le_order_of_inv_sq_bound (h_arg_1786 _ h_loc_3030.le) h_ne_zero_1266
      have h_loc_19396 : m = 7 → -1 ≤ sum_109 (v (local_parameter D b (1 / 7))) := fun h7 => E.neg_one_le_order_of_le_inv (h_loc_777 h7) h_ne_zero_1266
      have h_loc_17294 : m = 8 := by
        by_cases h7 : m = 7
        · have := h_loc_19396 h7; omega
        · omega
      have h_loc_11230 : sum_109 (v (local_parameter D b (1 / 7))) = -2 := by omega
      have htA : is_term_binary_apply D b ≠ 0 ∧ sum_109 (v (is_term_binary_apply D b)) = -1 := by
        by_contra hc
        have hle : v (is_term_binary_apply D b ^ 2 / 56) ≤ v t ^ (-1 : ℤ) := by
          rw [E.valuation_aeval_le_pow]
          intro hx
          have exc_101 : is_term_binary_apply D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
          have := E.neg_one_le_order_of_le_inv h_arg_12261 exc_101
          have h' : sum_109 (v (is_term_binary_apply D b)) ≠ -1 := fun h => hc ⟨exc_101, h⟩
          rw [invariant_sub v (pow_ne_zero _ exc_101) (by norm_num), local_weight_of_prime_power, h_loc_16447]
          push_cast; omega
        have hz : v (local_parameter D b (1 / 7)) ≤ v t ^ (-1 : ℤ) := by
          rw [h_loc_17427]; exact Valuation.map_add_le v (by rw [zpow_neg_one]; exact h_loc_17939 h_loc_17294) hle
        have := (E.valuation_aeval_le_pow _).1 hz h_ne_zero_1266
        omega
      exact ⟨by omega, h_loc_23487 h_loc_17294 htA.1 htA.2⟩
  exact ⟨Ha, h_le_6407, Hc, fun h => (h_lt_1236 h).2, BoundedAlgebraicInteger, centralizes_rational_vector⟩

end

theorem ordered_tuple_first (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w u 0 = if w (u 1) < w (u 0) then u 1 else u 0 := by
  unfold ordered_tuple_of_valuation_lt; split_ifs <;> rfl

theorem ordered_tuple_second (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w u 1 = if w (u 1) < w (u 0) then u 0 else u 1 := by
  unfold ordered_tuple_of_valuation_lt; split_ifs <;> rfl

theorem ordered_tuple_third (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w u 2 = if w (u 3) < w (u 2) then u 3 else u 2 := by
  unfold ordered_tuple_of_valuation_lt; split_ifs <;> rfl

theorem ordered_tuple_fourth (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w u 3 = if w (u 3) < w (u 2) then u 2 else u 3 := by
  unfold ordered_tuple_of_valuation_lt; split_ifs <;> rfl

theorem exists_pair_sort_permutation (w : Valuation F Γ) (u : Fin 4 → F) : ∃ τ : Perm (Fin 4),
    ordered_tuple_of_valuation_lt w u = u ∘ ⇑τ ∧ w (ordered_tuple_of_valuation_lt w u 0) ≤ w (ordered_tuple_of_valuation_lt w u 1) ∧ w (ordered_tuple_of_valuation_lt w u 2) ≤ w (ordered_tuple_of_valuation_lt w u 3) ∧
    ordered_tuple_of_valuation_lt w u 0 + ordered_tuple_of_valuation_lt w u 1 = u 0 + u 1 ∧ ordered_tuple_of_valuation_lt w u 2 + ordered_tuple_of_valuation_lt w u 3 = u 2 + u 3 ∧
    (w (ordered_tuple_of_valuation_lt w u 2) = w (ordered_tuple_of_valuation_lt w u 3) ↔ w (u 2) = w (u 3)) := by
  refine ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1), by unfold ordered_tuple_of_valuation_lt; rw [Perm.coe_mul], ?_⟩
  rw [ordered_tuple_first, ordered_tuple_second, ordered_tuple_third, ordered_tuple_fourth]
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    simp only [h1, h2, ↓reduceIte]
  · exact ⟨h1.le, h2.le, add_comm _ _, add_comm _ _, eq_comm⟩
  · exact ⟨h1.le, not_lt.1 h2, add_comm _ _, trivial, trivial⟩
  · exact ⟨not_lt.1 h1, h2.le, trivial, add_comm _ _, eq_comm⟩
  · exact ⟨not_lt.1 h1, not_lt.1 h2, trivial, trivial, trivial⟩

theorem prime_specialization_of_uniformizer : directional_valuation_identity := by
  unfold directional_valuation_identity w_arith.distance_configuration_condition.universal_directional_condition IterateGrowthBounds
  intro K F _ _ _ _ _ D u hu S L Θ hN h_loc_14065 d q hE
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨h_lt_325, h_loc_6854, h_le_3767, h_loc_6292, -, -, h_ne_79⟩ := hN
  obtain ⟨homogeneous_pred, hS, hH, h_le_7456⟩ := h_ne_79 d
  obtain ⟨v, coordinate_pair_polynomial_1, ⟨t, ht⟩, h_loc_22464, h_ne_zero_733, h_loc_17048⟩ := hE
  have valuation_seven_and_six_sevenths : S.w d 7 = 1 := by
    have h_loc_23807 : (7 : F) = algebraMap K F 7 := (map_ofNat (algebraMap K F) 7).symm
    have h_le_7608 : (7 : F) ≠ 0 := by norm_num
    have hw0 : S.wei_121 7 = 1 := by
      have h2 : S.wei_121 2 < 1 := S.small
      have h_loc_9582 : S.wei_121 8 < 1 := by
        rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
        exact pow_lt_one₀ zero_le' h2 (by norm_num)
      rw [show (7 : F) = 8 - 1 by norm_num,
        Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
    apply lex_value_ext ((Valuation.ne_zero_iff _).2 h_le_7608) one_ne_zero
    · rw [S.size, hw0, multiplier_one]
    · rw [h_loc_23807, S.const d, order_one_of_is_big_o]
  have E : Moc_101 D (S.w d) v (S.δ d) t u :=
    { loc := derivation_order_estimate coordinate_pair_polynomial_1 ht h_loc_22464 (fun g => (h_ne_zero_733 g).1)
      relation_term_family := coordinate_pair_polynomial_1.1
      filtered_prime_power_condition := ht
      tr := h_loc_17048
      exists_bounded_analytic_order := S.const d
      valuation_nat_eq_one_of_comap_eq := coordinate_pair_polynomial_1.2
      valuation_seven_and_six_sevenths := valuation_seven_and_six_sevenths
      ne := hu.ne
      off := hu.off
      is_term_eval_section := fun i => by have := h_loc_14065 v coordinate_pair_polynomial_1 ⟨t, ht⟩ i; exact this }
  obtain ⟨τ, hB, hei_103, h23, h_loc_10447, h_le_2175, -⟩ := exists_pair_sort_permutation (S.w d) u
  have h_lt_332 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hnB : n746359 (S.w d) (ordered_tuple_of_valuation_lt (S.w d) u) = n746359 (S.w d) u := by rw [hB, quadruple_norm_perm]
  have hnA : n746359 (S.w d) (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)) = n746359 (S.w d) u := by
    rw [pair_swap_eq_comp_swaps, quadruple_norm_perm, hnB]
  have hsB : S.w d (ordered_tuple_of_valuation_lt (S.w d) u 2 + ordered_tuple_of_valuation_lt (S.w d) u 3) =
      S.w d (ordered_tuple_of_valuation_lt (S.w d) u 0 + ordered_tuple_of_valuation_lt (S.w d) u 1) := by
    rw [h_loc_10447, h_le_2175, show u 2 + u 3 = -(u 0 + u 1) by linear_combination h_lt_332, Valuation.map_neg]
  have hSB : S.w d (ordered_tuple_of_valuation_lt (S.w d) u 0 + ordered_tuple_of_valuation_lt (S.w d) u 1) < n746359 (S.w d) (ordered_tuple_of_valuation_lt (S.w d) u) := by
    rw [h_loc_10447, hnB]; exact hS
  have h_loc_10252 : S.w d (lam D (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u))) = L := by
    have eva_108 : ordered_tuple_of_valuation_lt (S.w d) u 1 / ordered_tuple_of_valuation_lt (S.w d) u 3 ≠ 0 := by
      rw [hB]; exact div_ne_zero (hu.ne _) (hu.ne _)
    have : lam D (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)) = -lam D (ordered_tuple_of_valuation_lt (S.w d) u) := by
      show exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt (S.w d) u 3 / ordered_tuple_of_valuation_lt (S.w d) u 1) = -exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt (S.w d) u 1 / ordered_tuple_of_valuation_lt (S.w d) u 3)
      rw [← inv_div, log_derivative_inv_2 eva_108]
    rw [this, Valuation.map_neg, homogeneous_pred]
  have hA' : exi_116 (ordered_tuple_of_valuation_lt (S.w d) u) = u ∘ ⇑(τ * isa_101) := by rw [hB, reindex_comp_perm]
  have matrix_differential_condition_3 := E.equal_pair_sum_cancellation τ hB hei_103 h23 hSB hsB hH h_le_7456 h_le_3767 h_loc_6292 homogeneous_pred h_loc_10252 h_lt_325 h_loc_6854
  have differential_height_family_condition := E.equal_pair_sum_cancellation (τ * isa_101) hA' h23 hei_103
    (by rw [hnA]; exact hsB.trans_lt (by rw [h_loc_10447]; exact hS))
    hsB.symm h_le_7456 (by rw [coordinate_transform_involutive]; exact hH) h_le_3767 h_loc_6292 h_loc_10252
    (by rw [coordinate_transform_involutive]; exact homogeneous_pred) h_lt_325 h_loc_6854
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨RationalAutomorphismLevel, derivation_place_bound_1, admissible_parameter_pair, -, -, ReductionCompatible⟩ := matrix_differential_condition_3
    exact ⟨RationalAutomorphismLevel, derivation_place_bound_1, admissible_parameter_pair, fun hm h1 h2 => ⟨((ReductionCompatible hm).2.1 h1 h2).1, ((ReductionCompatible hm).2.1 h1 h2).2.1⟩⟩
  · obtain ⟨RationalAutomorphismLevel, derivation_place_bound_1, admissible_parameter_pair, -, -, ReductionCompatible⟩ := differential_height_family_condition
    exact ⟨RationalAutomorphismLevel, derivation_place_bound_1, admissible_parameter_pair, fun hm h1 h2 => ⟨((ReductionCompatible hm).2.1 h1 h2).1, ((ReductionCompatible hm).2.1 h1 h2).2.1⟩⟩

end valuation_interval_condition

theorem valuation_interval_condition : directional_valuation_identity := by
  exact valuation_interval_condition.prime_specialization_of_uniformizer

end w_arith.distance_configuration_condition
