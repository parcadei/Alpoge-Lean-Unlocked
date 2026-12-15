module

public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.ValuationBoundOfDerivationStability_M47497
import P.SubspaceBoundOfTrivialKernel_M18360

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone
namespace weighted_atlas_transform
namespace PolynomialMatrix_10
open int_102 int_102.Sub
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k k' : ℕ}

def scaled_pair_sum (D : Data_1 M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem monotone_scaled_pair_sum (D : Data_1 M k) (v : Fin k) : Monotone (scaled_pair_sum D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

theorem mem_product_filtration_iff {D : Data_1 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.map_111 e).1 ↔ ∀ v, x ∈ (valuation_bound_of_derivation_stability (D.g v) (scaled_pair_sum D v) e).1 := Fin_101.mem_iinf_iff_1

def replace_filtration_bounds (D : Data_1 M k) (R : Fin k → ℕ) (h : ∀ v, is_bounded_integral_filtration (D.z v) (R v)) : Data_1 M k := { D with R := R, int := h }

theorem data_ext {D D' : Data_1 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) : D' = D := by
  cases D
  cases D'
  congr

theorem exists_common_filtration_bound {N : Fin_101.{0} K} (D : Data_1 M k) (D' : Data_1 N k) :
    ∃ R : Fin k → ℕ, (∀ v, is_bounded_integral_filtration (D.z v) (R v)) ∧ ∀ v, is_bounded_integral_filtration (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩

theorem data_map_linear_form_mul {D D' : Data_1 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (wed_100 : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.map_111 (e + 1) = (D.map_111 e).map (linear_form_mul_matrix (D.g v 0 0) (D.g v 0 1) e) := by
  have node : valuation_bound_of_derivation_stability (D'.g v) (scaled_pair_sum D' v) (e + 1) =
      (valuation_bound_of_derivation_stability (D.g v) (scaled_pair_sum D v) e).map (linear_form_mul_matrix (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine valuation_map_linear_form_mul ?_ (fun j => ?_) e
    · simpa [scaled_pair_sum, hz, wed_100] using (D.int v).2.2
    · simp [scaled_pair_sum, hz, wed_100]
  have other : ∀ w ≠ v, (valuation_bound_of_derivation_stability (D'.g w) (scaled_pair_sum D' w) (e + 1)).exi_108 (linear_form_mul_matrix (D.g v 0 0) (D.g v 0 1) e) =
      valuation_bound_of_derivation_stability (D.g w) (scaled_pair_sum D w) e := fun w h => by
    have : scaled_pair_sum D' w = scaled_pair_sum D w := funext fun j => by rw [scaled_pair_sum, scaled_pair_sum, hz, hw w h]
    rw [hg, this, valuation_preimage_linear_form_mul (D.det w) (D.exists_uniform_weight_relation h) (monotone_scaled_pair_sum D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (mem_product_filtration_iff.1 hx v)
    refine ⟨y, mem_product_filtration_iff.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (mem_product_filtration_iff.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine mem_product_filtration_iff.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, mem_product_filtration_iff.1 hy w, rfl⟩, (other w h).ge (mem_product_filtration_iff.1 hy w)]

variable [Infinite K]

theorem model_at_level_le_iff {D : Data_1 M k} {e : ℕ} {𝔟 : SaturatedSiegelFamilyData M} : D.model_at_level e ≤ 𝔟 ↔ D.map_111 e ≤ 𝔟.b e :=
  ⟨fun h => (D.degree_piece_le_of_le le_rfl).trans (h e), D.model_at_level_le⟩

theorem model_at_level_congr {D : Data_1 M k} {D' : Data_1 M k'} {e : ℕ} (h : D'.map_111 e = D.map_111 e) : D'.model_at_level e = D.model_at_level e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [model_at_level_le_iff, model_at_level_le_iff, h]

private theorem step_eq_of_data_eq {D D' : Data_1 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (wed_100 : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons + 1) (a : ℝ) :
    D'.exi_107.step a = D.exi_107.step a := by
  have row : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.model_at_level (D'.exists_common_coordinate_indexing a) = D.model_at_level (D.exists_common_coordinate_indexing a)
  obtain h | ⟨h, h'⟩ : D'.exists_common_coordinate_indexing a = D.exists_common_coordinate_indexing a + 1 ∨ D'.exists_common_coordinate_indexing a = 0 ∧ D.exists_common_coordinate_indexing a = 0 := by
    simp only [Data_1.exists_common_coordinate_indexing, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, model_at_level_le_iff, model_at_level_le_iff, data_map_linear_form_mul hg hz wed_100 hw, map_le_iff_le_comap_2, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact model_at_level_congr (Sub.sub_eq_of_is_empty _ _)

private theorem vanishing_form_step_congr {D' : Data_1 M k} (a : ℝ) (n : ℕ) : ∀ D : Data_1 M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons + n → D'.exi_107.step a = D.exi_107.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq : D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [data_ext hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, wed_100⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up : D.R ≤ D.R + Pi.single v 1 := le_self_add
    let D₁ := replace_filtration_bounds D _ fun w => (D.int w).mono (up w)
    have sum : D₁.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons + 1 := by simp [D₁, replace_filtration_bounds, Data_1.arithmetic_compatibility_of_three_comparisons, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (step_eq_of_data_eq (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, replace_filtration_bounds]) (fun w h => by simp [D₁, replace_filtration_bounds, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, replace_filtration_bounds] using wed_100
    · simpa [D₁, replace_filtration_bounds, h] using le w

theorem replace_filtration_step_eq (D : Data_1 M k) (R : Fin k → ℕ) (h : ∀ v, is_bounded_integral_filtration (D.z v) (R v)) (a : ℝ) :
    (replace_filtration_bounds D R h).exi_107.step a = D.exi_107.step a := by
  have up : ∀ {D D' : Data_1 M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.exi_107.step a = D.exi_107.step a :=
    fun hg hz le => vanishing_form_step_congr a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int : ∀ v, is_bounded_integral_filtration (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := replace_filtration_bounds D _ int) (D := replace_filtration_bounds D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)

theorem form_specialization_eq (D : Data_1 M k) (R : Fin k → ℕ) (h : ∀ v, is_bounded_integral_filtration (D.z v) (R v)) (p : K × K) :
    (replace_filtration_bounds D R h).exi_107.exi_113 p = D.exi_107.exi_113 p :=
  Mri_100.ext (funext fun a => congrArg (SaturatedSiegelFamilyData.exi_113 · p) (replace_filtration_step_eq D R h a))

end PolynomialMatrix_10
end weighted_atlas_transform
end Ari_102
