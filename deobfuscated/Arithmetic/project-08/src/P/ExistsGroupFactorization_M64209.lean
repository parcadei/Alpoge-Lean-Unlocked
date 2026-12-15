module

public import P.Core_M91773
public import P.Core_M38654

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102.polynomial_matrix_compatibility
open int_102 int_102.Sub
variable (T : Closed_1) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev exists_group_factorization (φ : ℝ) (ι : Type) [Fintype ι] : T.toint_102.Sub ι := T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)

theorem shift_zero_eq_value (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem origin_mem_unit_cone_1 : T.o.pow ι ∈ T.C ι := T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι)
theorem factorization_eq_shift (φ : ℝ) : exists_group_factorization T φ ι = (T.shift (-φ) ι ⟨_, T.mem_valuation_subring_of_is_integral_2 ι⟩).1 := T.matrix_family_identity φ ⟨_, T.mem_valuation_subring_of_is_integral_2 ι⟩
theorem rotation_add (ϑ φ : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic ϑ (exists_group_factorization T φ ι) = exists_group_factorization T (ϑ + φ) ι := by
  rw [factorization_eq_shift, factorization_eq_shift, T.matrix_family_identity, ← T.shift_add, neg_add]
theorem group_factorization_monotone {φ φ' : ℝ} (h : φ ≤ φ') : exists_group_factorization T φ' ι ≤ exists_group_factorization T φ ι := by
  have := (T.shift (-φ') ι).monotone (show (⟨_, T.mem_valuation_subring_of_is_integral_2 ι⟩ : T.L ι) ≤ T.shift (φ' - φ) ι ⟨_, T.mem_valuation_subring_of_is_integral_2 ι⟩ from
    (T.shift_bounds (φ' - φ) ι (sub_nonneg.2 h)).1)
  rw [← T.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this
  rw [factorization_eq_shift, factorization_eq_shift]
  exact this
theorem relation_power_factorization {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (exists_group_factorization T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have := T.rel_shift_shift φ ι ⟨_, T.mem_valuation_subring_of_is_integral_2 ι⟩ (T.shift (-φ) ι ⟨_, T.mem_valuation_subring_of_is_integral_2 ι⟩)
  rw [← T.shift_add, add_neg_cancel, shift_zero_eq_value, (T.shift_bounds φ ι h).2] at this
  rw [factorization_eq_shift, this]

variable {T}
theorem relation_eq_sup_common_joins {X Y : T.toint_102.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ exists_group_factorization T φ ι) (Y ⊔ exists_group_factorization T φ ι) := by
  refine le_antisymm ?_ (iSup_le fun φ => T.rel_finset_sup_le_integral _ _ _)
  rw [T.relative_measure_eq_of_le X hX Y hY]
  refine iSup_le fun n => le_iSup_of_le (n : ℝ) (le_of_eq ?_)
  rw [← T.rel_sup_right_1 (X ⊔ _), sup_sup_distrib_right X Y]
theorem le_of_forall_le_sup {X Y : T.toint_102.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ exists_group_factorization T φ ι) : X ≤ Y := by
  refine T.strict ?_
  rw [T.relative_measure_eq_of_le X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.ree_100 (sup_le (sup_le (h n n.cast_nonneg) le_sup_left) le_sup_right)).le)
theorem eq_of_sup_eq_all {X Y : T.toint_102.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ exists_group_factorization T φ ι = Y ⊔ exists_group_factorization T φ ι) : X = Y :=
  le_antisymm (le_of_forall_le_sup hX hY fun φ _ => h φ ▸ le_sup_left) (le_of_forall_le_sup hY hX fun φ _ => h φ ▸ le_sup_left)
theorem shift_sup_eq_shift_of_restriction (ϑ φ : ℝ) {X : T.toint_102.Sub ι} (hX : X ∈ T.C ι) :
    T.exists_uniform_valuation_bound_of_is_algebraic ϑ X ⊔ exists_group_factorization T φ ι = (T.shift (-ϑ) ι ⟨_, T.matrix_mem (φ - ϑ) X hX⟩).1 :=
  (T.shift_sup_initial ϑ φ X hX).trans (T.matrix_family_identity ϑ ⟨_, T.matrix_mem (φ - ϑ) X hX⟩)
theorem rel_transform_eq (ϑ : ℝ) {X Y : T.toint_102.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.exists_uniform_valuation_bound_of_is_algebraic ϑ X) (T.exists_uniform_valuation_bound_of_is_algebraic ϑ Y) = T.rel X Y := by
  rw [relation_eq_sup_common_joins (T.iterate_mem_ratio_closure ϑ X hX) (T.iterate_mem_ratio_closure ϑ Y hY), relation_eq_sup_common_joins hX hY,
    ← (Equiv.subRight ϑ).iSup_comp (g := fun φ => T.rel (X ⊔ exists_group_factorization T φ ι) (Y ⊔ exists_group_factorization T φ ι))]
  refine iSup_congr fun φ => ?_
  rw [shift_sup_eq_shift_of_restriction ϑ φ hX, shift_sup_eq_shift_of_restriction ϑ φ hY, T.rel_shift_shift]
  rfl
theorem span_power_le_iff (ϑ : ℝ) {X Y : T.toint_102.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.exists_uniform_valuation_bound_of_is_algebraic ϑ X ≤ T.exists_uniform_valuation_bound_of_is_algebraic ϑ Y ↔ X ≤ Y :=
  ⟨fun h => T.strict (by rw [← rel_transform_eq ϑ hX hY, T.ree_100 h]),
    fun h => T.strict (by rw [rel_transform_eq ϑ hX hY, T.ree_100 h])⟩
theorem transform_bot_1 (ϑ : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic ϑ (⊥ : T.toint_102.Sub ι) = ⊥ :=
  eq_of_sup_eq_all (T.iterate_mem_ratio_closure ϑ _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [T.shift_sup_initial ϑ φ _ (T.bot_mem' ι), bot_sup_eq, bot_sup_eq, rotation_add, add_sub_cancel]
theorem span_power_reindex (ϑ h_loc_19482 : ℝ) {X : T.toint_102.Sub ι} (hX : X ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic ϑ (T.exists_uniform_valuation_bound_of_is_algebraic h_loc_19482 X) = T.exists_uniform_valuation_bound_of_is_algebraic (ϑ + h_loc_19482) X :=
  eq_of_sup_eq_all (T.iterate_mem_ratio_closure _ _ (T.iterate_mem_ratio_closure _ _ hX)) (T.iterate_mem_ratio_closure _ _ hX) fun φ => by
    rw [T.shift_sup_initial ϑ φ _ (T.iterate_mem_ratio_closure _ _ hX), shift_sup_eq_shift_of_restriction h_loc_19482 _ hX, T.matrix_family_identity, ← T.shift_add, shift_sup_eq_shift_of_restriction _ _ hX]
    simp only [neg_add, sub_sub]
theorem map_angle_submodule_le (t : Matrix κ ι ℤ) (φ : ℝ) : (exists_group_factorization T φ ι).map t ≤ exists_group_factorization T φ κ := by
  have := T.shift_map (-φ) t ⟨_, T.mem_valuation_subring_of_is_integral_2 ι⟩ ⟨_, T.mem_valuation_subring_of_is_integral_2 κ⟩
  simp only [sup_eq_right.2 (map_pow_le_pow_1 t T.o)] at this
  rw [factorization_eq_shift, factorization_eq_shift]
  exact le_sup_left.trans this.ge
theorem map_end_pow_apply (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toint_102.Sub ι} (hX : X ∈ T.C ι) :
    T.exists_uniform_valuation_bound_of_is_algebraic ϑ (X.map t) = (T.exists_uniform_valuation_bound_of_is_algebraic ϑ X).map t :=
  eq_of_sup_eq_all (T.iterate_mem_ratio_closure _ _ (T.matrix_mem_1 t X hX)) (T.matrix_mem_1 t _ (T.iterate_mem_ratio_closure _ _ hX)) fun φ => by
    have e : ∀ (ψ : ℝ) (Z : T.toint_102.Sub ι), (Z ⊔ exists_group_factorization T ψ ι).map t ⊔ exists_group_factorization T ψ κ = Z.map t ⊔ exists_group_factorization T ψ κ := fun ψ Z => by
      rw [Sub.subspace_correspondence_map_sup, sup_assoc, sup_eq_right.2 (map_angle_submodule_le t ψ)]
    have := T.shift_map (-ϑ) t ⟨_, T.matrix_mem (φ - ϑ) X hX⟩ (T.shift (-(φ - ϑ)) κ ⟨_, T.mem_valuation_subring_of_is_integral_2 κ⟩)
    rw [← shift_sup_eq_shift_of_restriction ϑ φ hX, ← T.shift_add, show -ϑ + -(φ - ϑ) = -φ by ring, ← factorization_eq_shift T φ, e] at this
    rw [shift_sup_eq_shift_of_restriction ϑ φ (T.matrix_mem_1 t X hX), ← this]
    simp only [← factorization_eq_shift, e]

theorem relative_measure_ne_top_1 {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (exists_group_factorization T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_monotone_left hX.2.1 _).trans (relation_power_factorization T h).le)
theorem relative_measure_shift {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.exists_uniform_valuation_bound_of_is_algebraic φ X) = T.rel X (exists_group_factorization T φ ι) := by rw [← hX.2.2 φ h, T.rel_inf_right]
theorem principal_part_shift_le_self {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) {φ : ℝ} (h : 0 ≤ φ) : T.exists_uniform_valuation_bound_of_is_algebraic φ X ≤ X :=
  hX.2.2 φ h ▸ inf_le_left
theorem positive_additive_eq_mul_one {l : ℝ → ℝ} (log_height_add_le_of_finrank_le : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by simpa using log_height_add_le_of_finrank_le 0 0 le_rfl le_rfl
  have hn : ∀ (n : ℕ) b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, log_height_add_le_of_finrank_le _ _ (by positivity) hb, ih, add_one_mul]
  have mono : ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := log_height_add_le_of_finrank_le b (c - b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c - b) (sub_nonneg.2 hbc)]
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ n * a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n * a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n * a⌋₊ 1 zero_le_one
    have h₆ := log_height_add_le_of_finrank_le (⌊n * a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra eva_108
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 eva_108))).1 hlt)
theorem relative_measure_eq_scaled_rank {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (exists_group_factorization T φ ι) = ENNReal.ofReal (φ * T.exi_111 X) := by
  have := positive_additive_eq_mul_one (l := fun a => (T.rel X (exists_group_factorization T a ι)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) h
  · rw [Closed_1.exi_111, ← this, ENNReal.ofReal_toReal (relative_measure_ne_top_1 hX h)]
  · have hle : T.exists_uniform_valuation_bound_of_is_algebraic (a + b) X ≤ T.exists_uniform_valuation_bound_of_is_algebraic a X := by
      rw [← span_power_reindex a b hX.1]
      exact (span_power_le_iff a (T.iterate_mem_ratio_closure _ _ hX.1) hX.1).2 (principal_part_shift_le_self hX hb)
    rw [← ENNReal.toReal_add (relative_measure_ne_top_1 hX ha) (relative_measure_ne_top_1 hX hb), ← relative_measure_shift hX ha,
      ← relative_measure_shift hX hb, ← relative_measure_shift hX (add_nonneg ha hb), T.rel_add hle (principal_part_shift_le_self hX ha),
      ← span_power_reindex a b hX.1, rel_transform_eq a hX.1 (T.iterate_mem_ratio_closure _ _ hX.1)]
theorem principal_part_measure_formula {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.exists_uniform_valuation_bound_of_is_algebraic φ X) = ENNReal.ofReal (φ * T.exi_111 X) := by rw [relative_measure_shift hX h, relative_measure_eq_scaled_rank hX h]
theorem principal_basis_unique {X Y : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) (hY : T.PrincipalPartBasis Y) (h : X ≤ Y) (hr : T.exi_111 X = T.exi_111 Y) :
    X = Y := by
  refine le_antisymm h (le_of_forall_le_sup hY.1 hX.1 fun φ hφ => T.strict ?_)
  have e := T.rel_add (le_sup_right : exists_group_factorization T φ ι ≤ X ⊔ exists_group_factorization T φ ι) (sup_le_sup_right h (exists_group_factorization T φ ι))
  rw [T.rel_sup_right_1, T.rel_sup_right_1, relative_measure_eq_scaled_rank hX hφ, relative_measure_eq_scaled_rank hY hφ, hr] at e
  have e' : T.rel (Y ⊔ exists_group_factorization T φ ι) (X ⊔ exists_group_factorization T φ ι) = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [← e, zero_add])
  exact le_zero_iff.1 ((T.rel_monotone_left le_sup_left _).trans e'.le)
theorem bot_basis_and_rank : T.PrincipalPartBasis (⊥ : T.toint_102.Sub ι) :=
  ⟨T.bot_mem' ι, bot_le, fun ϑ _ => by rw [bot_inf_eq, transform_bot_1]⟩
theorem minor_rank_bot : T.exi_111 (⊥ : T.toint_102.Sub ι) = 0 := by rw [Closed_1.exi_111, T.ree_100 bot_le, ENNReal.toReal_zero]
theorem principal_part_basis_pow : T.PrincipalPartBasis (T.o.pow ι) :=
  ⟨origin_mem_unit_cone_1 T, le_rfl, fun ϑ h => inf_eq_right.2 <| by
    have := group_factorization_monotone T (ι := ι) h
    rwa [factorization_eq_shift T 0, neg_zero, shift_zero_eq_value] at this⟩
theorem rank_pow_eq_card : T.exi_111 (T.o.pow ι) = Fintype.card ι := by
  rw [Closed_1.exi_111, relation_power_factorization T zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem matrix_kernel_intersection_measure (t : Matrix κ ι ℤ) {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) (hK : T.PrincipalPartBasis (X ⊓ exi_108 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.exists_uniform_valuation_bound_of_is_algebraic ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.exi_111 (X ⊓ exi_108 t ⊥)) =
      ENNReal.ofReal (ϑ * T.exi_111 X) := by
  rw [map_end_pow_apply ϑ t hX.1, ← principal_part_measure_formula hX h, T.rel_eq_map_add_kernel t (principal_part_shift_le_self hX h),
    ← relative_measure_eq_scaled_rank hK h, ← hX.2.2 ϑ h]
  congr 1
  exact T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_right_comm X _ X, inf_idem])

end Ari_102.polynomial_matrix_compatibility
