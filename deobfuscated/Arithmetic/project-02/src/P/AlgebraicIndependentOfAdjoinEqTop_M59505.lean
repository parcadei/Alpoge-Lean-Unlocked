module

public import P.MRingComplexityFiltration_M81685
import P.CompleteFiltrationOfFinsetSupEqTop_M39137
import P.ExistsAdditiveLpIsometry_M92571

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem complete_constant_filtration (c : ℝ) : IsCompleteFiltration (L := L) fun a => if a ≤ c then ⊤ else ⊥ := FiniteMeasureAverages.complete_constant_filtration c
def const (c : ℝ) : Mri_100 L := reindex_bounded_family (fun a => if a ≤ c then ⊤ else ⊥) (complete_constant_filtration c)
theorem complete_filtration_single_step (S : L) : IsCompleteFiltration fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  FiniteMeasureAverages.complete_filtration_single_step S
def algebraic_independent_of_adjoin_eq_top (S : L) : Mri_100 L := reindex_bounded_family (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (complete_filtration_single_step S)
theorem complete_filtration_shift (x : Mri_100 L) (c : ℝ) : IsCompleteFiltration fun a => x.step (a - c) := FiniteMeasureAverages.complete_filtration_shift x c
def represents_ultralimit_scalar_action (x : Mri_100 L) (c : ℝ) : Mri_100 L := reindex_bounded_family (fun a => x.step (a - c)) (complete_filtration_shift x c)
theorem complete_filtration_rescale_1 (t : ℝ≥0) (x : Mri_100 L) :
    IsCompleteFiltration fun a => if t = 0 then (const 0 : Mri_100 L).step a else x.step (a / t) := by
  by_cases ht : t = 0
  · simpa only [ht, ite_true] using (const 0 : Mri_100 L).step_is_complete_filtration
  · simpa only [ht, ite_false] using FiniteMeasureAverages.complete_filtration_rescale x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
def eval_weighted_homogeneous_scale (t : ℝ≥0) (x : Mri_100 L) : Mri_100 L :=
  reindex_bounded_family (fun a => if t = 0 then (const 0 : Mri_100 L).step a else x.step (a / t)) (complete_filtration_rescale_1 t x)
theorem complete_filtration_truncate (A : ℝ≥0) (x : Mri_100 L) :
    IsCompleteFiltration fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := FiniteMeasureAverages.complete_filtration_truncate A x
def prime_weight_bound_of_uniform_estimate (A : ℝ≥0) (x : Mri_100 L) : Mri_100 L :=
  reindex_bounded_family (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (complete_filtration_truncate A x)
theorem complete_filtration_round_up (δ θ : ℝ) (hδ : 0 < δ) (x : Mri_100 L) : IsCompleteFiltration fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  FiniteMeasureAverages.complete_filtration_round_up θ hδ x
def modular_transition (δ θ : ℝ) (hδ : 0 < δ) (x : Mri_100 L) : Mri_100 L :=
  reindex_bounded_family (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (complete_filtration_round_up δ θ hδ x)
theorem complete_filtration_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : Mri_100 L) : IsCompleteFiltration fun a => f (x.step a) :=
  FiniteMeasureAverages.complete_filtration_map_1 f.mono (C := 1) (fun a b _ => by rw [wed_100, wed_100, one_mul]) ht
    (CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by rw [wed_100, CompleteValuedLattice.val_bot])) x
def ultraproduct_order_hom_transfer {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) (x : Mri_100 L) :
    Mri_100 L' := reindex_bounded_family (fun a => f (x.step a)) (complete_filtration_map f wed_100 ht x)
theorem complete_filtration_map_1 {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (wed_100 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : Mri_100 L) :
    IsCompleteFiltration fun a => f (x.step a) := FiniteMeasureAverages.complete_filtration_map_1 f.mono wed_100 ht hb x
def map_filtration {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (wed_100 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : Mri_100 L) :
    Mri_100 L' := reindex_bounded_family (fun a => f (x.step a)) (complete_filtration_map_1 f C wed_100 ht hb x)
theorem complete_filtration_convolution (x y : Mri_100 L) :
    IsCompleteFiltration fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := FiniteMeasureAverages.complete_filtration_convolution x y
def pol_100 (x y : Mri_100 L) : Mri_100 L := reindex_bounded_family (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (complete_filtration_convolution x y)
structure ThresholdIndexedPath (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  finrank_span_aeval_le : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem complete_reindexed_filtration {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) : IsCompleteFiltration fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.finrank_span_aeval_le.elim fun _ hC => FiniteMeasureAverages.complete_reindexed_filtration h.mono hC x
def comp (φ : ℝ → ℝ) (h : ThresholdIndexedPath φ) (x : Mri_100 L) : Mri_100 L := reindex_bounded_family (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (complete_reindexed_filtration h x)
theorem complete_filtration_of_finset_sup_eq_top {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsCompleteFiltration fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := FiniteMeasureAverages.complete_filtration_of_finset_sup_eq_top s S β h
def polynomial_matrix_induction_step {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : Mri_100 L :=
  reindex_bounded_family (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (complete_filtration_of_finset_sup_eq_top s S β h)
theorem complete_filtration_sup (x y : Mri_100 L) : IsCompleteFiltration fun a => x.step a ⊔ y.step a := FiniteMeasureAverages.complete_filtration_sup x y
theorem complete_filtration_inf (x y : Mri_100 L) : IsCompleteFiltration fun a => x.step a ⊓ y.step a := FiniteMeasureAverages.complete_filtration_inf x y
instance : Lattice (Mri_100 L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := Mri_100.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := reindex_bounded_family _ (complete_filtration_sup x y)
  inf x y := reindex_bounded_family _ (complete_filtration_inf x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def valuation_model_of_spanning_family (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem valuation_difference_le (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (valuation_model_of_spanning_family b a S) - val (valuation_model_of_spanning_family b a T) ≤ 1 * (val S - val T) := by
  have exists_eval_growth_lipschitz := (Con_101.join_contraction (T ⊓ a) (S ⊓ a) b).trans (Con_101.controlled_product_inf_le_1 T S a)
  rw [Con_101.relative_value_eq_sub_of_le h, Con_101.relative_value_eq_sub_of_le (sup_le_sup_right (inf_le_inf_right a h) b)] at exists_eval_growth_lipschitz
  change val (S ⊓ a ⊔ b) - val b - (val (T ⊓ a ⊔ b) - val b) ≤ _
  linarith
def exists_residue_specialization (b a : L) [h : Fact (b ≤ a)] (x : Mri_100 L) : Mri_100 (Set.Icc b a) :=
  map_filtration (valuation_model_of_spanning_family b a) 1 (valuation_difference_le b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem const_step (c a : ℝ) : (const c : Mri_100 L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem single_step_apply (S : L) (a : ℝ) : (algebraic_independent_of_adjoin_eq_top S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem shift_step (x : Mri_100 L) (c a : ℝ) : (x.represents_ultralimit_scalar_action c).step a = x.step (a - c) := rfl
theorem unitriangular_reduction_step (t : ℝ≥0) (x : Mri_100 L) (a : ℝ) :
    (eval_weighted_homogeneous_scale t x).step a = if t = 0 then (const 0 : Mri_100 L).step a else x.step (a / t) := rfl
theorem scaled_filtration_step_1 {t : ℝ≥0} (ht : t ≠ 0) (x : Mri_100 L) (a : ℝ) : (eval_weighted_homogeneous_scale t x).step a = x.step (a / t) :=
  ite_eq_right ht
theorem truncated_filtration_step (A : ℝ≥0) (x : Mri_100 L) (a : ℝ) :
    (prime_weight_bound_of_uniform_estimate A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem rounded_filtration_step (δ θ : ℝ) (hδ : 0 < δ) (x : Mri_100 L) (a : ℝ) :
    (modular_transition δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem map_filtration_step {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht) (x : Mri_100 L) (a : ℝ) :
    (ultraproduct_order_hom_transfer f wed_100 ht x).step a = f (x.step a) := rfl
theorem const_step_eq_top {c a : ℝ} (h : a ≤ c) : (const c : Mri_100 L).step a = ⊤ := ite_eq_left h
theorem const_step_eq_bot_of_lt {c a : ℝ} (h : c < a) : (const c : Mri_100 L).step a = ⊥ := ite_eq_right h.not_ge
theorem step_eq_top_of_nonpos (S : L) {a : ℝ} (h : a ≤ 0) : (algebraic_independent_of_adjoin_eq_top S).step a = ⊤ := ite_eq_left h
theorem step_indicator (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (algebraic_independent_of_adjoin_eq_top S).step a = S := by
  rw [single_step_apply, ite_eq_right h₀.not_ge, ite_eq_left h₁]
theorem step_eq_bot_of_one_lt (S : L) {a : ℝ} (h : 1 < a) : (algebraic_independent_of_adjoin_eq_top S).step a = ⊥ := by
  rw [single_step_apply, ite_eq_right (by linarith), ite_eq_right h.not_ge]
@[simp] theorem scalar_action_zero (x : Mri_100 L) : x.represents_ultralimit_scalar_action 0 = x := by ext a; simp
theorem shift_shift_1 (x : Mri_100 L) (c d : ℝ) : (x.represents_ultralimit_scalar_action c).represents_ultralimit_scalar_action d = x.represents_ultralimit_scalar_action (c + d) := by
  ext a; simp only [shift_step]; congr 1; ring
@[simp] theorem map_filtration_step_1 {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C wed_100 ht hb) (x : Mri_100 L) (a : ℝ) :
    (map_filtration f C wed_100 ht hb x).step a = f (x.step a) := rfl
theorem sum_split_function (x y : Mri_100 L) (c : ℝ) :
    (pol_100 x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem comp_step (φ : ℝ → ℝ) (h : ThresholdIndexedPath φ) (x : Mri_100 L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem finite_sup_filtration_step {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (polynomial_matrix_induction_step s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem sup_step (x y : Mri_100 L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem step_inf_eq_bot_of_positive_sum (x y : Mri_100 L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem quotient_filtration_step (b a : L) [Fact (b ≤ a)] (x : Mri_100 L) (c : ℝ) : ((exists_residue_specialization b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem filtration_ext_of_dense {x y : Mri_100 L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) : x = y :=
  Mri_100.ext (funext fun a => le_antisymm (FiniteMeasureAverages.step_le_of_dense hD (fun b hb => (h b hb).le) a)
    (FiniteMeasureAverages.step_le_of_dense hD (fun b hb => (h b hb).ge) a))
theorem le_of_dense_bound {x y : Mri_100 L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) : x ≤ y :=
  FiniteMeasureAverages.step_le_of_dense hD h
theorem exists_strict_mono_step_representation {x : Mri_100 L} (hx : (Set.range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  FiniteMeasureAverages.exists_strict_mono_step_representation hx
section h_arg_8252
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include wed_100 in
theorem map_bot_eq_bot : f ⊥ = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by rw [wed_100, CompleteValuedLattice.val_bot])
theorem ultraproduct_transfer_const (c : ℝ) : ultraproduct_order_hom_transfer f wed_100 ht (const c) = const c := by
  ext a; simp only [map_filtration_step, const_step, apply_ite f, ht, map_bot_eq_bot f wed_100]
theorem residual_map_apply (S : L) : ultraproduct_order_hom_transfer f wed_100 ht (algebraic_independent_of_adjoin_eq_top S) = algebraic_independent_of_adjoin_eq_top (f S) := by
  ext a; simp only [map_filtration_step, single_step_apply, apply_ite f, ht, map_bot_eq_bot f wed_100]
theorem transfer_scale (t : ℝ≥0) (x : Mri_100 L) : ultraproduct_order_hom_transfer f wed_100 ht (eval_weighted_homogeneous_scale t x) = eval_weighted_homogeneous_scale t (ultraproduct_order_hom_transfer f wed_100 ht x) := by
  ext a; simp only [map_filtration_step, unitriangular_reduction_step, const_step, apply_ite f, ht, map_bot_eq_bot f wed_100]
theorem transfer_smul_1 (A : ℝ≥0) (x : Mri_100 L) : ultraproduct_order_hom_transfer f wed_100 ht (prime_weight_bound_of_uniform_estimate A x) = prime_weight_bound_of_uniform_estimate A (ultraproduct_order_hom_transfer f wed_100 ht x) := by
  ext a; simp only [map_filtration_step, truncated_filtration_step, apply_ite f, ht, map_bot_eq_bot f wed_100]
end h_arg_8252
end Mri_100

end Ari_102
