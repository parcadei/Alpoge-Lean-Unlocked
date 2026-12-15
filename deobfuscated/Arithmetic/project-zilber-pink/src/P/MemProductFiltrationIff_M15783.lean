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

theorem monotone_scaled_pair_sum (D : Data_1 M k) (v : Fin k) : Monotone (scaled_pair_sum D v) := fun _ _ hij =>
  (D.z v).anti (by gcongr)

theorem mem_product_filtration_iff {D : Data_1 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.map_111 e).1 ↔ ∀ v, x ∈ (valuation_bound_of_derivation_stability (D.g v) (scaled_pair_sum D v) e).1 :=
  Fin_101.mem_iinf_iff_1 (S := fun v => valuation_bound_of_derivation_stability (D.g v) (scaled_pair_sum D v) e)

def replace_filtration_bounds (D : Data_1 M k) (R : Fin k → ℕ) (h : ∀ v, is_bounded_integral_filtration (D.z v) (R v)) :
    Data_1 M k := { D with R := R, int := h }

theorem data_ext {D D' : Data_1 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) :
    D' = D := by
  cases D; cases D'; subst hg hz hR; rfl

private theorem bounded_integral_filtration_mono {N : Fin_101.{0} K} {z : N.F} {R R' : ℕ} (h : is_bounded_integral_filtration z R) (hR : R ≤ R') :
    is_bounded_integral_filtration z R' := by
  exact ⟨h.1, top_unique (h.2.1 ▸ z.anti (by gcongr)), le_bot_iff.1 (h.2.2 ▸ z.anti (by gcongr))⟩

theorem exists_common_filtration_bound {N : Fin_101.{0} K} (D : Data_1 M k) (D' : Data_1 N k) :
    ∃ R : Fin k → ℕ, (∀ v, is_bounded_integral_filtration (D.z v) (R v)) ∧ ∀ v, is_bounded_integral_filtration (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => bounded_integral_filtration_mono (D.int v) (le_max_left _ _),
    fun v => bounded_integral_filtration_mono (D'.int v) (le_max_right _ _)⟩

theorem data_map_linear_form_mul {D D' : Data_1 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (wed_100 : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.map_111 (e + 1) = (D.map_111 e).map (linear_form_mul_matrix (D.g v 0 0) (D.g v 0 1) e) := by
  have outside_exceptional_primes : ∀ w ≠ v, scaled_pair_sum D' w = scaled_pair_sum D w := fun w hw' =>
    funext fun j => by simp only [scaled_pair_sum, hz, hw w hw']
  have height_cons_one_le_sum : scaled_pair_sum D' v 0 = ⊥ := by simpa [scaled_pair_sum, hz, wed_100] using (D.int v).2.2
  have hvs : ∀ j, scaled_pair_sum D' v (j + 1) = scaled_pair_sum D v j := fun j => by simp [scaled_pair_sum, hz, wed_100]
  have h_loc_2874 := fun w (hw' : w ≠ v) => valuation_preimage_linear_form_mul (D.det w) (D.exists_uniform_weight_relation hw') (monotone_scaled_pair_sum D w) e
  have intermediate_field_valuation_condition_holds_3 := valuation_map_linear_form_mul (g := D.g v) height_cons_one_le_sum hvs e
  ext x
  rw [mem_product_filtration_iff, variable_pow_eq_sum_iff_map]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := variable_pow_eq_sum_iff_map.1 (intermediate_field_valuation_condition_holds_3 ▸ hg ▸ hx v)
    refine ⟨y, mem_product_filtration_iff.2 fun w => ?_, rfl⟩
    by_cases hw' : w = v
    · exact hw' ▸ hy
    · rw [← h_loc_2874 w hw', mem_matrix_preimage_iff]; simpa only [hg, outside_exceptional_primes w hw'] using hx w
  · rintro ⟨y, hy, rfl⟩ w
    rw [hg]
    by_cases hw' : w = v
    · subst hw'; rw [intermediate_field_valuation_condition_holds_3]; exact ⟨y, mem_product_filtration_iff.1 hy w, rfl⟩
    · rw [outside_exceptional_primes w hw', ← mem_matrix_preimage_iff, h_loc_2874 w hw']; exact mem_product_filtration_iff.1 hy w

variable [Infinite K]

theorem model_at_level_le_iff {D : Data_1 M k} {e : ℕ} {𝔟 : SaturatedSiegelFamilyData M} : D.model_at_level e ≤ 𝔟 ↔ D.map_111 e ≤ 𝔟.b e :=
  ⟨fun h => (D.degree_piece_le_of_le le_rfl).trans (SaturatedSiegelFamilyData.le_iff_pointwise.1 h e), D.model_at_level_le⟩

theorem model_at_level_congr {D : Data_1 M k} {D' : Data_1 M k'} {e : ℕ} (h : D'.map_111 e = D.map_111 e) :
    D'.model_at_level e = D.model_at_level e :=
  le_antisymm (model_at_level_le_iff.2 (h ▸ model_at_level_le_iff.1 le_rfl))
    (model_at_level_le_iff.2 (h ▸ model_at_level_le_iff.1 le_rfl))

private theorem step_eq_of_data_eq {D D' : Data_1 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (wed_100 : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons + 1) (a : ℝ) :
    D'.exi_107.step a = D.exi_107.step a := by
  show D'.model_at_level (D'.exists_common_coordinate_indexing a) = D.model_at_level (D.exists_common_coordinate_indexing a)
  have key : D'.exists_common_coordinate_indexing a = D.exists_common_coordinate_indexing a + 1 ∨ (D'.exists_common_coordinate_indexing a = 0 ∧ D.exists_common_coordinate_indexing a = 0) := by
    simp only [Data_1.exists_common_coordinate_indexing, hR]; push_cast; omega
  rcases key with hi | ⟨h0, h_loc_23187⟩
  · rw [hi]
    have hl : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h0 => D.det v (by simp_all [Matrix.det_fin_two])
    have hG := data_map_linear_form_mul hg hz wed_100 hw (D.exists_common_coordinate_indexing a)
    refine le_antisymm (model_at_level_le_iff.2 ?_) (model_at_level_le_iff.2 ?_)
    · rw [hG, map_le_iff_le_comap_2, (D.model_at_level _).sat _ _ _ hl]; exact model_at_level_le_iff.1 le_rfl
    · rw [← (D'.model_at_level _).sat _ _ _ hl, ← map_le_iff_le_comap_2, ← hG]; exact model_at_level_le_iff.1 le_rfl
  · rw [h0, h_loc_23187]
    exact SaturatedSiegelFamilyData.ext (funext fun e' => (D'.filtered_piece_zero_eq_bot e').trans (D.filtered_piece_zero_eq_bot e').symm)

private theorem vanishing_form_step_congr (a : ℝ) {D D' : Data_1 M k} (hg : D'.g = D.g) (hz : D'.z = D.z)
    (hle : D.R ≤ D'.R) : D'.exi_107.step a = D.exi_107.step a := by
  obtain ⟨n, h_loc_4634⟩ : ∃ n, D'.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons + n := Nat.exists_eq_add_of_le (Fintype.sum_mono hle)
  induction n generalizing D with
  | zero =>
    rw [data_ext hg hz (hle.eq_or_lt.resolve_right fun h =>
      (Fintype.sum_strictMono h).ne h_loc_4634.symm).symm]
  | succ n ih =>
    obtain ⟨-, v, wed_100⟩ := Pi.lt_def.1 <| lt_of_le_of_ne hle fun h => by
      simp only [Data_1.arithmetic_compatibility_of_three_comparisons, h] at h_loc_4634; omega
    let D₁ := replace_filtration_bounds D (D.R + Pi.single v 1) fun w => bounded_integral_filtration_mono (D.int w) (Nat.le_add_right _ _)
    have e1 : D₁.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons + 1 := by simp [D₁, replace_filtration_bounds, Data_1.arithmetic_compatibility_of_three_comparisons, Finset.sum_add_distrib]
    have hle₁ : D₁.R ≤ D'.R := fun w => by
      have := hle w
      by_cases h : w = v <;> simp [D₁, replace_filtration_bounds, h] <;> omega
    rw [ih (D := D₁) hg hz hle₁ (by omega)]
    exact step_eq_of_data_eq (D := D) (D' := D₁) (v := v) rfl rfl (by simp [D₁, replace_filtration_bounds])
      (fun w hw => by simp [D₁, replace_filtration_bounds, hw]) e1 a

theorem replace_filtration_step_eq (D : Data_1 M k) (R : Fin k → ℕ) (h : ∀ v, is_bounded_integral_filtration (D.z v) (R v)) (a : ℝ) :
    (replace_filtration_bounds D R h).exi_107.step a = D.exi_107.step a := by
  let E := replace_filtration_bounds D (fun v => max (D.R v) (R v)) fun v => bounded_integral_filtration_mono (D.int v) (le_max_left _ _)
  rw [← vanishing_form_step_congr a (D := replace_filtration_bounds D R h) (D' := E) rfl rfl fun v => le_max_right _ _,
    vanishing_form_step_congr a (D := D) (D' := E) rfl rfl fun v => le_max_left _ _]

theorem form_specialization_eq (D : Data_1 M k) (R : Fin k → ℕ) (h : ∀ v, is_bounded_integral_filtration (D.z v) (R v)) (p : K × K) :
    (replace_filtration_bounds D R h).exi_107.exi_113 p = D.exi_107.exi_113 p := by
  unfold Data_1.exi_107; congr 2; exact funext (replace_filtration_step_eq D R h)

end PolynomialMatrix_10
end weighted_atlas_transform
end Ari_102
