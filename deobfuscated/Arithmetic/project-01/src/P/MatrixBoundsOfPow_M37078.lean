module

public import P.StepPairingEqIntegral_M95519
public import P.BasePowMono_M19577
public import P.ContDiffAtComplexLinearApply_M23373

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Fin_101 int_102 int_102.Sub
variable {R : Type} [CommRing R] {M : Fin_101.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_bounds_of_pow (X : M.Sub Unit) : eta_100 (M := M) (X.pow ι) = Fintype.card ι * eta_100 X := by
  rw [eta_100, ← bot_pow_1 (ι := ι), M.relative_measure_pow_1, ENNReal.toReal_mul, ENNReal.toReal_natCast, eta_100]

theorem bounded_ratio_matrix_image (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    eta_100 (M := M) (A ⊓ X.pow ι) ≤ eta_100 (M := M) (A ⊓ exi_108 t ⊥ ⊓ X.pow ι) + eta_100 (M := M) (A.map t ⊓ X.pow κ) := by
  have h : eta_100 (M := M) ((A ⊓ X.pow ι).map t) ≤ eta_100 (M := M) (A.map t ⊓ X.pow κ) :=
    ratio_multiplier_mono ((map_inf_le_1 t _ _).trans (inf_le_inf_left _ (map_pow_le_pow_1 t X)))
  rw [weight_eq_map_add_inf_ker t, inf_right_comm]
  linarith

theorem relative_measure_map_formula (t : Matrix κ ι R) (B : M.Sub κ) :
    eta_100 (M := M) (⊤ : M.Sub ι) + eta_100 (M := M) (B ⊓ map t ⊤) = eta_100 (M := M) (B.exi_108 t) + eta_100 (M := M) (map t ⊤) := by
  rw [weight_eq_map_add_inf_ker t (B.exi_108 t), weight_eq_map_add_inf_ker t ⊤, map_inf_preimage_eq, ← comap_inf_1, inf_bot_eq, top_inf_eq, inf_comm B]
  ring

theorem bounded_ratio_matrix_preimage (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    eta_100 (M := M) (⊤ ⊓ X.pow ι) + eta_100 (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      eta_100 (M := M) (B.exi_108 t ⊓ X.pow ι) + eta_100 (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le : (X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (map_monomial_1 t le_top) (map_pow_le_pow_1 t X)
  have h₁ := Con_101.inf_val_sub_le (L := M.Sub κ) B le
  have h₂ := weight_eq_map_add_inf_ker (M := M) t (X.pow ι)
  have h₃ := weight_eq_map_add_inf_ker (M := M) t (X.pow ι ⊓ B.exi_108 t)
  rw [map_inf_comap, inf_assoc, ← comap_inf_1, inf_bot_eq, inf_comm _ B] at h₃
  simp only [val_eq_ratio_multiplier] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.exi_108 t)]
  linarith

def submodule_level_value (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  eta_100 (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then eta_100 S else 0
def subspace_discrepancy (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, submodule_level_value x S a

theorem subspace_discrepancy_eq_bilinear (x : M.F) (S : M.Sub Unit) : subspace_discrepancy x S = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) x := by
  simp only [subspace_discrepancy, submodule_level_value, pow_unit_1, Mri_100.step_pairing_eq_integral, val_eq_ratio_multiplier]

theorem submodule_level_eq_zero_of_empty [IsEmpty ι] (x : M.F) (S : M.Sub ι) : submodule_level_value x S = 0 := by
  funext a
  simp [submodule_level_value, sub_eq_of_is_empty S ⊥, bottom_weight_eq_zero]

section Power
variable (M ι) [Nonempty ι]
theorem inv_card_nnreal_ne_zero : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp
abbrev measure_index_1 : Type := (M.small_range_specialization _ (inv_card_nnreal_ne_zero ι)).Sub ι
variable {M ι}
def subobject_observable (S : M.Sub ι) : measure_index_1 M ι := S
theorem normalized_measure_eq (S : M.Sub ι) : val (subobject_observable S) = eta_100 S / Fintype.card ι := by
  change ((((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) * M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, eta_100, div_eq_inv_mul]
  simp
variable (ι)
def lift_unit_subspace : M.Sub Unit →o measure_index_1 M ι := ⟨fun U => U.pow ι, fun _ _ h => span_insert_one_pow_mono h⟩
theorem lift_submodule_val (U : M.Sub Unit) : val (lift_unit_subspace ι U) = val U := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [val_eq_ratio_multiplier U, ← mul_div_cancel_left₀ (eta_100 U) this, ← matrix_bounds_of_pow, ← normalized_measure_eq]
  rfl
theorem lift_submodule_top : lift_unit_subspace ι (⊤ : M.Sub Unit) = ⊤ := mul_pow_factorization
def submodule_filtration (x : M.F) : Mri_100 (measure_index_1 M ι) := Mri_100.ultraproduct_order_hom_transfer (lift_unit_subspace ι) (lift_submodule_val ι) (lift_submodule_top ι) x
theorem dist_submodule_filtration (x y : M.F) : dist (submodule_filtration ι x) (submodule_filtration ι y) = dist x y :=
  Mri_100.dist_ultraproduct_transfer _ _ _ (fun U V => inf_pow U V) x y
theorem local_test_filtration_eq (x : M.F) : isi_100 (submodule_filtration ι x) = isi_100 x := (Mri_100.pairing_le_and_norm_eq _ _ _ x x).2
theorem submodule_filtration_add (x y : M.F) : submodule_filtration ι (x ⊞₂ y) = submodule_filtration ι x ⊞₂ submodule_filtration ι y :=
  Mri_100.transfer_cone_add _ _ _ x y (by
    rw [matrix_family_bilinear_form, matrix_family_bilinear_form, ← local_test_filtration_eq ι x, ← local_test_filtration_eq ι y, ← dist_submodule_filtration ι x y]; rfl)
variable {ι}
theorem subspace_filtration_integral_formula (x : M.F) (S : M.Sub ι) (a : ℝ) : submodule_level_value x S a = Fintype.card ι *
    (val (subobject_observable S ⊓ (submodule_filtration ι x).step a) - if a ≤ 0 then val (subobject_observable S) else 0) := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : val (subobject_observable S ⊓ (submodule_filtration ι x).step a) = eta_100 (M := M) (S ⊓ (x.step a).pow ι) / Fintype.card ι :=
    normalized_measure_eq (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, normalized_measure_eq, submodule_level_value, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
theorem discrepancy_eq_card_mul_pairing (x : M.F) (S : M.Sub ι) : subspace_discrepancy x S = Fintype.card ι * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (subobject_observable S)) (submodule_filtration ι x) := by
  simp only [subspace_discrepancy, subspace_filtration_integral_formula, integral_const_mul, Mri_100.step_pairing_eq_integral]
end Power

theorem integrable_submodule_level_value (x : M.F) (S : M.Sub ι) : Integrable (submodule_level_value x S) := by
  cases isEmpty_or_nonempty ι
  · rw [submodule_level_eq_zero_of_empty]; exact integrable_zero _ _ _
  · exact funext (subspace_filtration_integral_formula x S) ▸ (Mri_100.integrable_meet_step_sub _ _).const_mul _

theorem discrepancy_superadditive (x y : M.F) (S : M.Sub ι) : subspace_discrepancy x S + subspace_discrepancy y S ≤ subspace_discrepancy (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [subspace_discrepancy, submodule_level_eq_zero_of_empty]
  · rw [discrepancy_eq_card_mul_pairing, discrepancy_eq_card_mul_pairing, discrepancy_eq_card_mul_pairing, submodule_filtration_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (pairing_box_add_of_opposite _ _ _) (Nat.cast_nonneg _)

theorem exists_discrepancy_norm_bound (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, subspace_discrepancy x S ≤ C * isi_100 x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [subspace_discrepancy, submodule_level_eq_zero_of_empty]⟩
  · refine ⟨Fintype.card ι * isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (subobject_observable S)), mul_nonneg (Nat.cast_nonneg _) (matrix_norm_nonneg _),
      fun x => ?_⟩
    rw [discrepancy_eq_card_mul_pairing, mul_assoc, ← local_test_filtration_eq ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_bilinear_form_le_1 _ _)) (Nat.cast_nonneg _)

theorem discrepancy_scalar_action (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    subspace_discrepancy ((Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action c) S = eta_100 (M := M) (S ⊓ U.pow ι) + c * eta_100 S := by
  cases isEmpty_or_nonempty ι
  · simp [subspace_discrepancy, submodule_level_eq_zero_of_empty, sub_eq_of_is_empty S ⊥, bottom_weight_eq_zero]
  · have : (Fintype.card ι : ℝ) ≠ 0 := by simp
    have e : submodule_filtration ι ((Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action c) = (Mri_100.algebraic_independent_of_adjoin_eq_top (lift_unit_subspace ι U)).represents_ultralimit_scalar_action c := by
      rw [← Mri_100.residual_map_apply _ (lift_submodule_val ι)  (lift_submodule_top ι)]; rfl
    have e' : val (subobject_observable S ⊓ lift_unit_subspace ι U) = eta_100 (M := M) (S ⊓ U.pow ι) / Fintype.card ι :=
      normalized_measure_eq (M := M) (S ⊓ U.pow ι)
    rw [discrepancy_eq_card_mul_pairing, e, Mri_100.pairing_translate_right, Mri_100.bilinear_residual_eq_val_inf, Mri_100.residual_total_eq_val, e', normalized_measure_eq]
    field_simp

theorem subspace_discrepancy_top (x : M.F) : subspace_discrepancy x (⊤ : M.Sub ι) = Fintype.card ι * x.mul_volume_ball_le_lintegral_of_circle_average := by
  have e : ∀ a, submodule_level_value x (⊤ : M.Sub ι) a = Fintype.card ι * submodule_level_value x (⊤ : M.Sub Unit) a := fun a => by
    simp only [submodule_level_value, top_inf_eq, matrix_bounds_of_pow, rank_top_eq_card, Fintype.card_unit]
    split_ifs <;> ring
  rw [subspace_discrepancy, funext e, integral_const_mul, ← subspace_discrepancy, subspace_discrepancy_eq_bilinear, Mri_100.residual_top, Mri_100.bilinear_form_const_left, one_mul]

theorem subspace_discrepancy_bot (x : M.F) : subspace_discrepancy x (⊥ : M.Sub ι) = 0 := by simp [subspace_discrepancy, submodule_level_value, bottom_weight_eq_zero]

theorem subspace_rank_comparison {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x : M.F}
    {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, eta_100 (M := M) (A ⊓ X.pow _) + eta_100 (M := M) (B ⊓ X.pow _) ≤
      eta_100 (M := M) (C ⊓ X.pow _) + eta_100 (M := M) (D ⊓ X.pow _)) (e : eta_100 A + eta_100 B = eta_100 C + eta_100 D) :
    subspace_discrepancy x A + subspace_discrepancy x B ≤ subspace_discrepancy x C + subspace_discrepancy x D := by
  rw [subspace_discrepancy, subspace_discrepancy, subspace_discrepancy, subspace_discrepancy, ← integral_add (integrable_submodule_level_value _ _) (integrable_submodule_level_value _ _),
    ← integral_add (integrable_submodule_level_value _ _) (integrable_submodule_level_value _ _)]
  refine integral_mono ((integrable_submodule_level_value _ _).add (integrable_submodule_level_value _ _))
    ((integrable_submodule_level_value _ _).add (integrable_submodule_level_value _ _)) fun a => ?_
  have := h (x.step a)
  simp only [submodule_level_value]
  split_ifs <;> linarith

theorem subspace_discrepancy_supermodular (x : M.F) (A B : M.Sub ι) : subspace_discrepancy x A + subspace_discrepancy x B ≤ subspace_discrepancy x (A ⊔ B) + subspace_discrepancy x (A ⊓ B) :=
  subspace_rank_comparison (fun X => by
    simpa only [inf_comm (X.pow ι), val_eq_ratio_multiplier] using Con_101.meet_value_supermodular (L := M.Sub ι) (X.pow ι) A B)
    (weight_sup_add_weight_inf A B).symm

theorem discrepancy_le_kernel_add_image (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    subspace_discrepancy x A ≤ subspace_discrepancy x (A ⊓ exi_108 t ⊥ : M.Sub ι) + subspace_discrepancy x (A.map t : M.Sub κ) := by
  have := subspace_rank_comparison (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ exi_108 t ⊥) (D := A.map t)
    (fun X => by simpa [bottom_weight_eq_zero] using bounded_ratio_matrix_image X t A) (by rw [bottom_weight_eq_zero, weight_eq_map_add_inf_ker t A]; ring)
  rwa [subspace_discrepancy_bot, add_zero] at this

theorem discrepancy_image_inter_le (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) : subspace_discrepancy x (⊤ : M.Sub ι) + subspace_discrepancy x (B ⊓ map t ⊤ : M.Sub κ) ≤
    subspace_discrepancy x (B.exi_108 t : M.Sub ι) + subspace_discrepancy x (map t ⊤ : M.Sub κ) :=
  subspace_rank_comparison (fun X => bounded_ratio_matrix_preimage X t B) (relative_measure_map_formula t B)

theorem discrepancy_zero_of_generated {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), GeneratedSublattice 𝒰 ι S → subspace_discrepancy x S ≤ 0) (gen : ∀ U ∈ 𝒰, subspace_discrepancy x U = 0)
    {S : M.Sub ι} (hS : GeneratedSublattice 𝒰 ι S) : subspace_discrepancy x S = 0 := by
  have top : ∀ (ι : Type) [Fintype ι], subspace_discrepancy x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [subspace_discrepancy_top, hm, mul_zero]
  have exists_kernel_vector_or_bounded_multiplier : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), GeneratedSublattice 𝒰 ι A → GeneratedSublattice 𝒰 ι B → subspace_discrepancy x A = 0 → subspace_discrepancy x B = 0 →
      subspace_discrepancy x (A ⊔ B) = 0 ∧ subspace_discrepancy x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := subspace_discrepancy_supermodular x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have prime_degree_bounds_map_cast_int_matrix : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), GeneratedSublattice 𝒰 ι A → subspace_discrepancy x A = 0 →
      subspace_discrepancy x (A.map t : M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := discrepancy_le_kernel_add_image x t A
    have h₂ := le _ _ (a.inf ((GeneratedSublattice.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact subspace_discrepancy_bot x
  | inf a b ha hb => exact (exists_kernel_vector_or_bounded_multiplier _ _ _ a b ha hb).2
  | sup a b ha hb => exact (exists_kernel_vector_or_bounded_multiplier _ _ _ a b ha hb).1
  | map t a ha => exact prime_degree_bounds_map_cast_int_matrix _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := prime_degree_bounds_map_cast_int_matrix _ _ t ⊤ (.top ι) (top ι)
    have h₁ := discrepancy_image_inter_le x t B
    have h₂ := (exists_kernel_vector_or_bounded_multiplier _ _ _ b ((GeneratedSublattice.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith

theorem pairing_zero_of_steps {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h : ∀ S, GeneratedSublattice 𝒰 Unit S → subspace_discrepancy x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.SubspaceDivisorData 𝒰 Unit) : matrix_family_bilinear_form x y = 0 := by
  have step : ∀ a, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a)) x = 0 := fun a => by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hn : 0 < isi_100 x + 1 := by linarith [matrix_norm_nonneg x]
    obtain ⟨S, hS, mab_100⟩ := hy a ((ε / (isi_100 x + 1)) ^ 2) (by positivity)
    have h₁ := pairing_sub_profile_bound x (Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a)) (Mri_100.algebraic_independent_of_adjoin_eq_top S)
    rw [matrix_family_pairing_comm x (Mri_100.algebraic_independent_of_adjoin_eq_top S), ← subspace_discrepancy_eq_bilinear, h S hS, sub_zero, matrix_family_pairing_comm] at h₁
    rw [← Mri_100.dist_sq_eq_controlled_product] at mab_100
    have h₂ := (lt_div_iff₀ hn).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) mab_100)
    nlinarith [dist_nonneg (x := Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a)) (y := Mri_100.algebraic_independent_of_adjoin_eq_top S)]
  simp [matrix_family_pairing_comm x, Mri_100.integrable_and_pairing_eq_integral y, step, hm]

end Ari_102.PrimeLocalAnalysis
