import P.ExistsDenominatorOfPolynomialRelation_M70909
import P.ModularSizeMulLe_M64882
import P.LogNormSpanFormula_M17749
import P.ExistsSmallNonzeroIdealElement_M82500

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open NumberField Module _root_.AbcStatement_1

theorem arithmetic_product_nonneg (n : ℤ) : 0 ≤ w_arith.derivation_finset_prod n := Real.log_nonneg (le_max_left _ _)

theorem abs_int_cast_le_exp (n : ℤ) : |(n : ℝ)| ≤ Real.exp (w_arith.derivation_finset_prod n) := by
  rw [w_arith.derivation_finset_prod, Real.exp_log (by positivity)]
  exact le_max_right _ _

theorem integer_product_bound_mono {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : w_arith.derivation_finset_prod m ≤ w_arith.derivation_finset_prod n :=
  Real.log_le_log (by positivity) (max_le_max le_rfl h)

theorem integer_weight_le_log {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : w_arith.derivation_finset_prod n ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB h)

theorem derivation_product_le {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) :
    w_arith.derivation_finset_prod n ≤ E := by
  simpa using integer_weight_le_log (Real.one_le_exp hE) h

theorem integer_height_mul_le (m n : ℤ) : w_arith.derivation_finset_prod (m * n) ≤ w_arith.derivation_finset_prod m + w_arith.derivation_finset_prod n := by
  have hm : (1 : ℝ) ≤ max 1 |(m : ℝ)| := le_max_left _ _
  have hn : (1 : ℝ) ≤ max 1 |(n : ℝ)| := le_max_left _ _
  rw [w_arith.derivation_finset_prod, w_arith.derivation_finset_prod, w_arith.derivation_finset_prod, ← Real.log_mul (by positivity) (by positivity), Int.cast_mul,
    abs_mul]
  refine Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le hm hn) ?_)
  gcongr <;> exact le_max_right _ _

theorem log_int_cast_nat {w : ℕ} (hw : 1 ≤ w) : w_arith.derivation_finset_prod (w : ℤ) = Real.log w := by
  rw [w_arith.derivation_finset_prod, Int.cast_natCast, Nat.abs_cast, max_eq_right (by exact_mod_cast hw)]

variable {F : Type} [Field F] [NumberField F]

theorem one_le_number_field_log_bound_1 : 1 ≤ w_arith.translated_modular_norm.number_field_log_bound F :=
  le_add_of_nonneg_right <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ w_arith.translated_modular_norm.lie_hom_of_commutator x := Real.log_nonneg (le_max_left _ _)

theorem lie_hom_map_zero : w_arith.translated_modular_norm.lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  simpa [w_arith.derivation_finset_prod] using ExplicitBounds_1.NumberFieldIdeals_2.log_height_int_cast (F := F) 0

private theorem ideal_norm_le_exp (x : 𝓞 F) (w : InfinitePlace F) :
    w (x : F) ≤ Real.exp (w_arith.translated_modular_norm.lie_hom_of_commutator x) := by
  rw [w_arith.translated_modular_norm.lie_hom_of_commutator, Real.exp_log (by positivity), ← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (le_max_right _ _)

theorem ht_coe_le (x : 𝓞 F) : ht (x : F) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator x := by
  have h := ExplicitBounds_1.NumberFieldIdeals_2.log_norm_span_formula F x 1 one_ne_zero
  have hlo_136 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  simp only [hlo_136, Ideal.absNorm_top, Nat.cast_one, Real.log_one, add_zero,
    ExplicitBounds_1.NumberFieldIdeals_2.log_residue_norm, map_one, Int.cast_one, abs_one, zero_add, div_one] at h
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w_arith.translated_modular_norm.lie_hom_of_commutator x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact max_le (Real.one_le_exp (integer_invariant_nonneg x)) (ideal_norm_le_exp x w)
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← h] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Module.finrank_pos)

private theorem log_norm_eq_log_residue_norm {x : 𝓞 F} (hx : x ≠ 0) :
    w_arith.derivation_finset_prod (Algebra.norm ℤ x) = ExplicitBounds_1.NumberFieldIdeals_2.log_residue_norm x :=
  ExplicitBounds_1.NumberFieldIdeals_2.int_log_eq_log_abs _ (Algebra.norm_ne_zero_iff.mpr hx)

theorem norm_height_le_finrank_mul (x : 𝓞 F) : w_arith.derivation_finset_prod (Algebra.norm ℤ x) ≤ finrank ℚ F * w_arith.translated_modular_norm.lie_hom_of_commutator x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w_arith.derivation_finset_prod, lie_hom_map_zero]
  · exact log_norm_eq_log_residue_norm hx ▸ (ExplicitBounds_1.NumberFieldIdeals_2.norm_le_finrank_mul x hx).2

theorem log_norm_eq_sum_infinite_places (x : 𝓞 F) (hx : x ≠ 0) :
    w_arith.derivation_finset_prod (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
  rw [log_norm_eq_log_residue_norm hx, ExplicitBounds_1.NumberFieldIdeals_2.sum_log_infinite_places_eq_log_norm x hx]

theorem log_bound_iff (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    w_arith.translated_modular_norm.lie_hom_of_commutator x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ⟨fun h w => (ideal_norm_le_exp x w).trans (Real.exp_le_exp.2 h),
    ExplicitBounds_1.NumberFieldIdeals_2.height_le_of_archimedean_bounds x hL⟩

theorem modular_norm_add (n : ℤ) (x : 𝓞 F) : w_arith.translated_modular_norm.lie_hom_of_commutator (n • x) ≤ w_arith.derivation_finset_prod n + w_arith.translated_modular_norm.lie_hom_of_commutator x := by
  rw [zsmul_eq_mul, ← ExplicitBounds_1.NumberFieldIdeals_2.log_height_int_cast (F := F)]
  exact ExplicitBounds_1.NumberFieldIdeals_2.modular_size_mul_le _ _

theorem height_le_mul_integral {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) :
    w_arith.translated_modular_norm.lie_hom_of_commutator x ≤ w_arith.translated_modular_norm.lie_hom_of_commutator ((w : 𝓞 F) * x) := by
  rw [w_arith.translated_modular_norm.lie_hom_of_commutator, w_arith.translated_modular_norm.lie_hom_of_commutator]
  push_cast
  rw [house_nat_mul]
  gcongr
  exact le_mul_of_one_le_left (house_nonneg _) (by exact_mod_cast hw)

theorem height_sum_le_add_card {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, w_arith.translated_modular_norm.lie_hom_of_commutator (g i) ≤ B) : w_arith.translated_modular_norm.lie_hom_of_commutator (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lie_hom_map_zero, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hga := h a (Finset.mem_insert_self a s)
    have hmax : max (w_arith.translated_modular_norm.lie_hom_of_commutator (g a)) (w_arith.translated_modular_norm.lie_hom_of_commutator (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (hga.trans (le_add_of_nonneg_right s.card.cast_nonneg)) hs
    linarith [ExplicitBounds_1.NumberFieldIdeals_2.modular_norm_bound (g a) (∑ i ∈ s, g i)]

theorem number_field_exp_multiple_bound (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : ∀ w, 0 < t w) (hN : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (w_arith.translated_modular_norm.number_field_log_bound F) * t w :=
  ExplicitBounds_1.NumberFieldIdeals_2.exists_small_nonzero_ideal_element_2 I hI t ht hN

def integer_log_size_infinite_place_laws : Prop := ∀ (F : Type) [Field F] [NumberField F],
  1 ≤ w_arith.translated_modular_norm.number_field_log_bound F ∧ ∀ x y : 𝓞 F,
  w_arith.translated_modular_norm.lie_hom_of_commutator (x * y) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator x + w_arith.translated_modular_norm.lie_hom_of_commutator y ∧
  w_arith.translated_modular_norm.lie_hom_of_commutator (x + y) ≤ max (w_arith.translated_modular_norm.lie_hom_of_commutator x) (w_arith.translated_modular_norm.lie_hom_of_commutator y) + 1 ∧ w_arith.translated_modular_norm.lie_hom_of_commutator (-x) = w_arith.translated_modular_norm.lie_hom_of_commutator x ∧
  0 ≤ w_arith.translated_modular_norm.lie_hom_of_commutator x ∧
  (y ≠ 0 → w_arith.translated_modular_norm.lie_hom_of_commutator x ≤ w_arith.translated_modular_norm.lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * w_arith.translated_modular_norm.lie_hom_of_commutator y) ∧
  ht (x : F) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator x ∧ w_arith.derivation_finset_prod (Algebra.norm ℤ x) ≤ finrank ℚ F * w_arith.translated_modular_norm.lie_hom_of_commutator x ∧
  (x ≠ 0 → w_arith.derivation_finset_prod (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (w_arith.translated_modular_norm.lie_hom_of_commutator x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧
  ∀ n : ℤ, w_arith.translated_modular_norm.lie_hom_of_commutator (n : 𝓞 F) = w_arith.derivation_finset_prod n

theorem number_field_polynomial_bound_holds_6 : integer_log_size_infinite_place_laws := fun _ _ _ =>
  ⟨one_le_number_field_log_bound_1, fun x y => ⟨ExplicitBounds_1.NumberFieldIdeals_2.modular_size_mul_le x y, ExplicitBounds_1.NumberFieldIdeals_2.modular_norm_bound x y,
    ExplicitBounds_1.NumberFieldIdeals_2.norm_neg_2 x, integer_invariant_nonneg x, ExplicitBounds_1.NumberFieldIdeals_2.translated_norm_rank_bound x y, ht_coe_le x,
    norm_height_le_finrank_mul x, log_norm_eq_sum_infinite_places x, fun _ hL => log_bound_iff x hL, ExplicitBounds_1.NumberFieldIdeals_2.log_height_int_cast⟩⟩

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
