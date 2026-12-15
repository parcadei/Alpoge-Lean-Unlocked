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
theorem rotation_add (ϑ φ : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic ϑ (exists_group_factorization T φ ι) = exists_group_factorization T (ϑ + φ) ι := (Closed_1.matrix_pow_prod_add_single ϑ φ (origin_mem_unit_cone_1 T)).symm
theorem group_factorization_monotone {φ φ' : ℝ} (h : φ ≤ φ') : exists_group_factorization T φ' ι ≤ exists_group_factorization T φ ι := Closed_1.span_power_bound_antitone_1 h (origin_mem_unit_cone_1 T)
theorem relation_power_factorization {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (exists_group_factorization T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have ho := origin_mem_unit_cone_1 T (ι := ι)
  rw [← Closed_1.rel_transform_eq (-φ) ho (T.iterate_mem_ratio_closure φ _ ho), ← Closed_1.matrix_pow_prod_add_single _ _ ho, neg_add_cancel,
    Closed_1.zero_stage_eq_self ho, T.matrix_family_identity (-φ) ⟨_, T.mem_valuation_subring_of_is_integral_2 ι⟩, neg_neg]
  exact (T.shift_bounds φ ι h).2

variable {T}
private theorem rel_sup_right_cancel (X Y W : T.toint_102.Sub ι) : T.rel (X ⊔ W) (Y ⊔ W) = T.rel X (Y ⊔ W) := by
  rw [← T.rel_sup_right_1 (X ⊔ W), ← T.rel_sup_right_1 X, sup_assoc, sup_eq_right.2 (le_sup_right : W ≤ Y ⊔ W)]
theorem relation_eq_sup_common_joins {X Y : T.toint_102.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ exists_group_factorization T φ ι) (Y ⊔ exists_group_factorization T φ ι) := by
  have mono : Monotone fun φ : ℝ => T.rel (X ⊔ exists_group_factorization T φ ι) (Y ⊔ exists_group_factorization T φ ι) := fun a b hab => by
    simp only [rel_sup_right_cancel]
    exact T.rel_antitone_right_1 X (sup_le_sup_left (group_factorization_monotone T hab) Y)
  exact tendsto_nhds_unique (Closed_1.tendsto_relation_of_factorizations hX hY) (tendsto_atTop_iSup mono)
theorem le_of_forall_le_sup {X Y : T.toint_102.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ exists_group_factorization T φ ι) : X ≤ Y :=
  Closed_1.le_of_forall_le_sup hX hY fun n => h n n.cast_nonneg
theorem eq_of_sup_eq_all {X Y : T.toint_102.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ exists_group_factorization T φ ι = Y ⊔ exists_group_factorization T φ ι) : X = Y :=
  le_antisymm (le_of_forall_le_sup hX hY fun φ _ => le_sup_left.trans (h φ).le)
    (le_of_forall_le_sup hY hX fun φ _ => le_sup_left.trans (h φ).ge)
theorem shift_sup_eq_shift_of_restriction (ϑ φ : ℝ) {X : T.toint_102.Sub ι} (hX : X ∈ T.C ι) :
    T.exists_uniform_valuation_bound_of_is_algebraic ϑ X ⊔ exists_group_factorization T φ ι = (T.shift (-ϑ) ι ⟨_, T.matrix_mem (φ - ϑ) X hX⟩).1 :=
  (T.shift_sup_initial ϑ φ X hX).trans (T.matrix_family_identity ϑ ⟨_, T.matrix_mem (φ - ϑ) X hX⟩)
theorem rel_transform_eq (ϑ : ℝ) {X Y : T.toint_102.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.exists_uniform_valuation_bound_of_is_algebraic ϑ X) (T.exists_uniform_valuation_bound_of_is_algebraic ϑ Y) = T.rel X Y := Closed_1.rel_transform_eq ϑ hX hY
theorem span_power_le_iff (ϑ : ℝ) {X Y : T.toint_102.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.exists_uniform_valuation_bound_of_is_algebraic ϑ X ≤ T.exists_uniform_valuation_bound_of_is_algebraic ϑ Y ↔ X ≤ Y := Closed_1.transform_le_transform_iff ϑ hX hY
theorem transform_bot_1 (ϑ : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic ϑ (⊥ : T.toint_102.Sub ι) = ⊥ := Closed_1.transform_bot_1 ϑ
theorem span_power_reindex (ϑ h_loc_19482 : ℝ) {X : T.toint_102.Sub ι} (hX : X ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic ϑ (T.exists_uniform_valuation_bound_of_is_algebraic h_loc_19482 X) = T.exists_uniform_valuation_bound_of_is_algebraic (ϑ + h_loc_19482) X :=
  (Closed_1.matrix_pow_prod_add_single ϑ h_loc_19482 hX).symm
theorem map_angle_submodule_le (t : Matrix κ ι ℤ) (φ : ℝ) : (exists_group_factorization T φ ι).map t ≤ exists_group_factorization T φ κ := by
  rw [← Closed_1.map_end_pow_apply φ t (origin_mem_unit_cone_1 T)]
  exact (Closed_1.transform_le_transform_iff φ (T.matrix_mem_1 t _ (origin_mem_unit_cone_1 T)) (origin_mem_unit_cone_1 T)).2 (map_pow_le_pow_1 t _)
theorem map_end_pow_apply (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toint_102.Sub ι} (hX : X ∈ T.C ι) :
    T.exists_uniform_valuation_bound_of_is_algebraic ϑ (X.map t) = (T.exists_uniform_valuation_bound_of_is_algebraic ϑ X).map t := Closed_1.map_end_pow_apply ϑ t hX

theorem relative_measure_ne_top_1 {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (exists_group_factorization T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_monotone_left hX.2.1 _).trans_eq (relation_power_factorization T h))
theorem relative_measure_shift {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.exists_uniform_valuation_bound_of_is_algebraic φ X) = T.rel X (exists_group_factorization T φ ι) := by
  rw [← hX.2.2 φ h, T.rel_inf_right]
theorem principal_part_shift_le_self {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) {φ : ℝ} (h : 0 ≤ φ) : T.exists_uniform_valuation_bound_of_is_algebraic φ X ≤ X :=
  T.ackermann_iterate_bound φ h X hX.1
theorem positive_additive_eq_mul_one {l : ℝ → ℝ} (log_height_add_le_of_finrank_le : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by
    have e := log_height_add_le_of_finrank_le 0 0 le_rfl le_rfl
    rw [add_zero] at e
    linarith
  have mono : ∀ x y, 0 ≤ x → x ≤ y → l x ≤ l y := fun x y hx hxy => by
    have e := log_height_add_le_of_finrank_le x (y - x) hx (sub_nonneg.2 hxy)
    rw [add_sub_cancel] at e
    linarith [hpos (y - x) (sub_nonneg.2 hxy)]
  have nsmul : ∀ (n : ℕ) x, 0 ≤ x → l (n * x) = n * l x := fun n x hx => by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, log_height_add_le_of_finrank_le _ _ (by positivity) hx, ih]; ring
  have c0 := hpos 1 zero_le_one
  have err : ∀ n : ℕ, 0 < n → |l a - a * l 1| * n ≤ l 1 := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : ((⌊(n : ℝ) * a⌋₊ : ℕ) : ℝ) ≤ n * a := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * a < (⌊(n : ℝ) * a⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    have e1 := mono _ _ (Nat.cast_nonneg _) h1
    have e2 := mono _ _ (by positivity) h2.le
    have f1 := nsmul ⌊(n : ℝ) * a⌋₊ 1 zero_le_one
    have f2 := nsmul (⌊(n : ℝ) * a⌋₊ + 1) 1 zero_le_one
    push_cast at f2
    rw [mul_one] at f1 f2
    rw [nsmul n a ha, f1] at e1
    rw [nsmul n a ha, f2] at e2
    rw [← abs_of_pos hn', ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 c0, mul_le_mul_of_nonneg_right h2.le c0]
  by_contra eva_108
  have hd : 0 < |l a - a * l 1| := abs_pos.2 (sub_ne_zero.2 eva_108)
  obtain ⟨n, hn⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  have form_nonneg_of_mem : 0 < n := Nat.cast_pos.1 ((div_nonneg c0 hd.le).trans_lt hn)
  rw [div_lt_iff₀ hd] at hn
  nlinarith [err n form_nonneg_of_mem]
theorem relative_measure_eq_scaled_rank {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (exists_group_factorization T φ ι) = ENNReal.ofReal (φ * T.exi_111 X) :=
  (relative_measure_shift hX h).symm.trans (hX.rel_transform_eq h)
theorem principal_part_measure_formula {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.exists_uniform_valuation_bound_of_is_algebraic φ X) = ENNReal.ofReal (φ * T.exi_111 X) := hX.rel_transform_eq h
theorem principal_basis_unique {X Y : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) (hY : T.PrincipalPartBasis Y) (h : X ≤ Y) (hr : T.exi_111 X = T.exi_111 Y) :
    X = Y := hX.eq_of_le_of_coatom hY h hr.ge
theorem bot_basis_and_rank : T.PrincipalPartBasis (⊥ : T.toint_102.Sub ι) := Closed_1.bot_basis_and_rank.1
theorem minor_rank_bot : T.exi_111 (⊥ : T.toint_102.Sub ι) = 0 := Closed_1.bot_basis_and_rank.2
theorem principal_part_basis_pow : T.PrincipalPartBasis (T.o.pow ι) := Closed_1.principal_part_basis_pow.1
theorem rank_pow_eq_card : T.exi_111 (T.o.pow ι) = Fintype.card ι := Closed_1.principal_part_basis_pow.2
theorem matrix_kernel_intersection_measure (t : Matrix κ ι ℤ) {X : T.toint_102.Sub ι} (hX : T.PrincipalPartBasis X) (hK : T.PrincipalPartBasis (X ⊓ exi_108 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.exists_uniform_valuation_bound_of_is_algebraic ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.exi_111 (X ⊓ exi_108 t ⊥)) =
      ENNReal.ofReal (ϑ * T.exi_111 X) := by
  have e := T.rel_eq_map_add_kernel t (T.ackermann_iterate_bound ϑ h X hX.1)
  have k : T.rel (X ⊓ exi_108 t ⊥) (T.exists_uniform_valuation_bound_of_is_algebraic ϑ X) = T.rel (X ⊓ exi_108 t ⊥) (T.exists_uniform_valuation_bound_of_is_algebraic ϑ (X ⊓ exi_108 t ⊥)) := by
    refine T.rel_eq_of_inf_eq ?_
    rw [← hX.2.2 ϑ h, ← hK.2.2 ϑ h, inf_left_idem, inf_assoc, inf_left_comm _ X, inf_left_idem, inf_assoc]
  rw [Closed_1.map_end_pow_apply ϑ t hX.1, ← hX.rel_transform_eq h, ← hK.rel_transform_eq h, ← k, e]

end Ari_102.polynomial_matrix_compatibility
