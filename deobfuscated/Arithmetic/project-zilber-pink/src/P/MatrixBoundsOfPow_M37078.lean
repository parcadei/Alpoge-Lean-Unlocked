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
  simpa [eta_100, bot_pow_1, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (M.toRelativeSubmoduleMeasure.relative_measure_pow_1 ι X ⊥)

theorem bounded_ratio_matrix_image (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    eta_100 (M := M) (A ⊓ X.pow ι) ≤
      eta_100 (M := M) (A ⊓ exi_108 t ⊥ ⊓ X.pow ι) + eta_100 (M := M) (A.map t ⊓ X.pow κ) := by
  rw [inf_right_comm]
  have h := Con_101.val_mono (le_inf (map_monomial_1 t (@inf_le_left _ _ A _))
    ((map_monomial_1 t inf_le_right).trans (map_pow_le_pow_1 t X)))
  rw [val_eq_ratio_multiplier, val_eq_ratio_multiplier] at h
  linarith [weight_eq_map_add_inf_ker t (A ⊓ X.pow ι)]

theorem relative_measure_map_formula (t : Matrix κ ι R) (B : M.Sub κ) :
    eta_100 (M := M) (⊤ : M.Sub ι) + eta_100 (M := M) (B ⊓ map t ⊤) =
      eta_100 (M := M) (B.exi_108 t) + eta_100 (M := M) (map t ⊤) := by
  have h₁ := weight_eq_map_add_inf_ker t (⊤ : M.Sub ι)
  have h₂ := weight_eq_map_add_inf_ker t (exi_108 t B)
  rw [← top_inf_eq (exi_108 t B), map_inf_comap, inf_assoc, ← comap_inf_1, inf_bot_eq] at h₂
  simp only [top_inf_eq, inf_comm _ B] at h₁ h₂
  linarith

theorem bounded_ratio_matrix_preimage (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    eta_100 (M := M) (⊤ ⊓ X.pow ι) + eta_100 (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      eta_100 (M := M) (B.exi_108 t ⊓ X.pow ι) + eta_100 (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have h₂ := weight_eq_map_add_inf_ker t (X.pow ι ⊓ exi_108 t B)
  rw [map_inf_comap, inf_assoc, ← comap_inf_1, inf_bot_eq, inf_comm _ B] at h₂
  have h₃ := Con_101.inf_val_sub_le B (le_inf (map_monomial_1 t le_top) (map_pow_le_pow_1 t X))
  simp only [val_eq_ratio_multiplier] at h₃
  rw [top_inf_eq, inf_comm (exi_108 t B), inf_assoc B]
  linarith [weight_eq_map_add_inf_ker t (X.pow ι)]

def submodule_level_value (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  eta_100 (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then eta_100 S else 0

def subspace_discrepancy (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, submodule_level_value x S a

theorem subspace_discrepancy_eq_bilinear (x : M.F) (S : M.Sub Unit) : subspace_discrepancy x S = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) x := by
  rw [Mri_100.step_pairing_eq_integral, subspace_discrepancy]
  congr 1 with a
  rw [submodule_level_value, pow_unit_1, val_eq_ratio_multiplier, val_eq_ratio_multiplier]

theorem submodule_level_eq_zero_of_empty [IsEmpty ι] (x : M.F) (S : M.Sub ι) : submodule_level_value x S = 0 := by
  funext a
  simp [submodule_level_value, sub_eq_of_is_empty S ⊥, bottom_weight_eq_zero]

section Power

variable (M ι) [Nonempty ι]

theorem inv_card_nnreal_ne_zero : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp

abbrev measure_index_1 : Type := (M.small_range_specialization _ (inv_card_nnreal_ne_zero ι)).Sub ι

variable {M ι}

def subobject_observable (S : M.Sub ι) : measure_index_1 M ι := S

theorem normalized_measure_eq (S : M.Sub ι) : val (subobject_observable S) = eta_100 S / Fintype.card ι :=
  (bounded_ratio_of_smul M _ (inv_card_nnreal_ne_zero ι) S).trans (by rw [div_eq_inv_mul]; simp)

variable (ι)

def lift_unit_subspace : M.Sub Unit →o measure_index_1 M ι := ⟨fun U => U.pow ι, fun _ _ h => span_insert_one_pow_mono h⟩

theorem lift_submodule_val (U : M.Sub Unit) : val (lift_unit_subspace ι U) = val U := by
  change Con_101.val (subobject_observable (int_102.Sub.pow ι U)) = _
  rw [normalized_measure_eq, matrix_bounds_of_pow, Fin_101.val_eq_ratio_multiplier, mul_div_cancel_left₀ _ (by positivity)]

theorem lift_submodule_top : lift_unit_subspace ι (⊤ : M.Sub Unit) = ⊤ := int_102.Sub.mul_pow_factorization

def submodule_filtration (x : M.F) : Mri_100 (measure_index_1 M ι) := Mri_100.ultraproduct_order_hom_transfer (lift_unit_subspace ι) (lift_submodule_val ι) (lift_submodule_top ι) x

theorem dist_submodule_filtration (x y : M.F) : dist (submodule_filtration ι x) (submodule_filtration ι y) = dist x y :=
  Mri_100.dist_ultraproduct_transfer _ (lift_submodule_val ι) (lift_submodule_top ι) (fun U V => int_102.Sub.inf_pow U V) x y

theorem local_test_filtration_eq (x : M.F) : isi_100 (submodule_filtration ι x) = isi_100 x := by
  have h0 : submodule_filtration ι (0 : M.F) = 0 := Mri_100.order_transfer_zero _ (lift_submodule_val ι) (lift_submodule_top ι)
  rw [MetricCone.isi_100, MetricCone.isi_100, ← h0, dist_submodule_filtration]

theorem submodule_filtration_add (x y : M.F) : submodule_filtration ι (x ⊞₂ y) = submodule_filtration ι x ⊞₂ submodule_filtration ι y :=
  Mri_100.transfer_binary_sum _ (lift_submodule_val ι) (lift_submodule_top ι) (fun U V => int_102.Sub.inf_pow U V) x y

variable {ι}

theorem subspace_filtration_integral_formula (x : M.F) (S : M.Sub ι) (a : ℝ) : submodule_level_value x S a = Fintype.card ι *
    (val (subobject_observable S ⊓ (submodule_filtration ι x).step a) - if a ≤ 0 then val (subobject_observable S) else 0) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [show (submodule_filtration ι x).step a = int_102.Sub.pow ι (x.step a) from
    Mri_100.map_filtration_step _ (lift_submodule_val ι) (lift_submodule_top ι) x a, submodule_level_value]
  change _ = _ * (Con_101.val (subobject_observable (S ⊓ int_102.Sub.pow ι (x.step a))) - _)
  rw [normalized_measure_eq, normalized_measure_eq, mul_sub, mul_div_cancel₀ _ hc]
  split_ifs <;> simp [mul_div_cancel₀ _ hc]

theorem discrepancy_eq_card_mul_pairing (x : M.F) (S : M.Sub ι) :
    subspace_discrepancy x S = Fintype.card ι * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (subobject_observable S)) (submodule_filtration ι x) := by
  rw [subspace_discrepancy, Mri_100.step_pairing_eq_integral, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (subspace_filtration_integral_formula x S))

end Power

theorem integrable_submodule_level_value (x : M.F) (S : M.Sub ι) : Integrable (submodule_level_value x S) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact submodule_level_eq_zero_of_empty x S ▸ integrable_zero _ _ _
  · exact funext (subspace_filtration_integral_formula x S) ▸ (Mri_100.integrable_meet_step_sub (subobject_observable S) (submodule_filtration ι x)).const_mul _

private theorem subspace_discrepancy_empty [IsEmpty ι] (x : M.F) (S : M.Sub ι) : subspace_discrepancy x S = 0 := by
  simp [subspace_discrepancy, submodule_level_eq_zero_of_empty x S]

theorem discrepancy_superadditive (x y : M.F) (S : M.Sub ι) : subspace_discrepancy x S + subspace_discrepancy y S ≤ subspace_discrepancy (x ⊞₂ y) S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [subspace_discrepancy_empty]
  · rw [discrepancy_eq_card_mul_pairing, discrepancy_eq_card_mul_pairing, discrepancy_eq_card_mul_pairing, submodule_filtration_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (MetricCone.pairing_box_add_of_opposite _ _ _) (Nat.cast_nonneg _)

theorem exists_discrepancy_norm_bound (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, subspace_discrepancy x S ≤ C * isi_100 x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, le_rfl, fun x => by simp [subspace_discrepancy_empty]⟩
  refine ⟨Fintype.card ι * MetricCone.isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (subobject_observable S)),
    mul_nonneg (Nat.cast_nonneg _) dist_nonneg, fun x => ?_⟩
  rw [discrepancy_eq_card_mul_pairing, mul_assoc, ← local_test_filtration_eq ι x]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (MetricCone.abs_bilinear_form_le_1 _ _)) (by positivity)

theorem discrepancy_scalar_action (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    subspace_discrepancy ((Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action c) S = eta_100 (M := M) (S ⊓ U.pow ι) + c * eta_100 S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [subspace_discrepancy_empty, sub_eq_of_is_empty S ⊥, sub_eq_of_is_empty (S ⊓ U.pow ι) ⊥, Fin_101.bottom_weight_eq_zero]
  have hP : submodule_filtration ι ((Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action c) = (submodule_filtration ι (Mri_100.algebraic_independent_of_adjoin_eq_top U)).represents_ultralimit_scalar_action c := rfl
  have hV : val (subobject_observable S ⊓ lift_unit_subspace ι U) = Fin_101.eta_100 (S ⊓ int_102.Sub.pow ι U) / Fintype.card ι :=
    normalized_measure_eq (S ⊓ int_102.Sub.pow ι U)
  rw [discrepancy_eq_card_mul_pairing, hP, Mri_100.pairing_translate_right, show submodule_filtration ι (Mri_100.algebraic_independent_of_adjoin_eq_top U) = Mri_100.algebraic_independent_of_adjoin_eq_top (lift_unit_subspace ι U)
    from Mri_100.residual_map_apply _ _ _ _, Mri_100.bilinear_residual_eq_val_inf, Mri_100.residual_total_eq_val, hV, normalized_measure_eq]
  field_simp

theorem subspace_discrepancy_top (x : M.F) : subspace_discrepancy x (⊤ : M.Sub ι) = Fintype.card ι * x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← Mri_100.pairing_top_eq, ← subspace_discrepancy_eq_bilinear, subspace_discrepancy, subspace_discrepancy, ← integral_const_mul]
  congr 1 with a
  simp only [submodule_level_value, top_inf_eq, matrix_bounds_of_pow, Fin_101.rank_top_eq_card]; split_ifs <;> simp [mul_sub]

theorem subspace_discrepancy_bot (x : M.F) : subspace_discrepancy x (⊥ : M.Sub ι) = 0 := by
  simp [subspace_discrepancy, submodule_level_value, Fin_101.bottom_weight_eq_zero]

theorem subspace_rank_comparison {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {x : M.F} {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, eta_100 (M := M) (A ⊓ X.pow _) + eta_100 (M := M) (B ⊓ X.pow _) ≤
      eta_100 (M := M) (C ⊓ X.pow _) + eta_100 (M := M) (D ⊓ X.pow _)) (e : eta_100 A + eta_100 B = eta_100 C + eta_100 D) :
    subspace_discrepancy x A + subspace_discrepancy x B ≤ subspace_discrepancy x C + subspace_discrepancy x D := by
  have hI {ι : Type} [Fintype ι] (T : M.Sub ι) := integrable_submodule_level_value x T
  rw [subspace_discrepancy, subspace_discrepancy, subspace_discrepancy, subspace_discrepancy, ← integral_add (hI A) (hI B), ← integral_add (hI C) (hI D)]
  refine integral_mono ((hI A).add (hI B)) ((hI C).add (hI D)) fun a => ?_
  simp only [submodule_level_value]; split_ifs <;> linarith [h (x.step a)]

theorem subspace_discrepancy_supermodular (x : M.F) (A B : M.Sub ι) :
    subspace_discrepancy x A + subspace_discrepancy x B ≤ subspace_discrepancy x (A ⊔ B) + subspace_discrepancy x (A ⊓ B) := by
  refine subspace_rank_comparison (fun X => ?_) (by rw [Fin_101.weight_sup_add_weight_inf])
  have h1 := Fin_101.weight_sup_add_weight_inf (A ⊓ int_102.Sub.pow ι X) (B ⊓ int_102.Sub.pow ι X)
  rw [inf_inf_inf_comm, inf_idem] at h1
  linarith [Fin_101.ratio_multiplier_mono (sup_le (inf_le_inf_right (int_102.Sub.pow ι X) (le_sup_left (b := B)))
    (inf_le_inf_right (int_102.Sub.pow ι X) (le_sup_right (a := A))))]

theorem discrepancy_le_kernel_add_image (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    subspace_discrepancy x A ≤ subspace_discrepancy x (A ⊓ exi_108 t ⊥ : M.Sub ι) + subspace_discrepancy x (A.map t : M.Sub κ) := by
  simpa [subspace_discrepancy_bot] using subspace_rank_comparison (x := x) (B := (⊥ : M.Sub ι))
    (fun X => by simpa [Fin_101.bottom_weight_eq_zero] using bounded_ratio_matrix_image X t A)
    (by rw [Fin_101.bottom_weight_eq_zero, Fin_101.weight_eq_map_add_inf_ker t A]; ring)

theorem discrepancy_image_inter_le (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) :
    subspace_discrepancy x (⊤ : M.Sub ι) + subspace_discrepancy x (B ⊓ map t ⊤ : M.Sub κ) ≤
      subspace_discrepancy x (B.exi_108 t : M.Sub ι) + subspace_discrepancy x (map t ⊤ : M.Sub κ) :=
  subspace_rank_comparison (fun X => bounded_ratio_matrix_preimage X t B) (relative_measure_map_formula t B)

theorem discrepancy_zero_of_generated {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), GeneratedSublattice 𝒰 ι S → subspace_discrepancy x S ≤ 0)
    (gen : ∀ U ∈ 𝒰, subspace_discrepancy x U = 0) {S : M.Sub ι} (hS : GeneratedSublattice 𝒰 ι S) : subspace_discrepancy x S = 0 := by
  induction hS with
  | gen hU => exact gen _ hU
  | bot ι => exact subspace_discrepancy_bot x
  | @inf ι _ A B hA hB h_arg_9163 h_arg_14040 | @sup ι _ A B hA hB h_arg_9163 h_arg_14040 =>
    linarith [subspace_discrepancy_supermodular x A B, le _ _ (hA.sup hB), le _ _ (hA.inf hB)]
  | @map ι κ _ _ t A hA h_arg_9163 =>
    linarith [discrepancy_le_kernel_add_image x t A, le _ _ (int_102.GeneratedSublattice.map t hA),
      le _ _ (hA.inf (int_102.GeneratedSublattice.comap t (int_102.GeneratedSublattice.bot _)))]
  | @comap ι κ _ _ t B hB h_arg_14040 =>
    have htop := subspace_discrepancy_top (ι := ι) x
    have hT : int_102.GeneratedSublattice 𝒰 κ (int_102.Sub.map t ⊤) := int_102.GeneratedSublattice.map t (int_102.GeneratedSublattice.top ι)
    rw [hm, mul_zero] at htop
    linarith [discrepancy_image_inter_le x t B, subspace_discrepancy_supermodular x B (int_102.Sub.map t ⊤),
      le _ _ hT, le _ _ (hB.sup hT), le _ _ (int_102.GeneratedSublattice.comap t hB)]

private theorem residual_pairing_eq_zero {𝒰 : Set (M.Sub Unit)} {x : M.F}
    (h : ∀ S, GeneratedSublattice 𝒰 Unit S → subspace_discrepancy x S = 0) {T : M.Sub Unit} (hT : T ∈ M.SubspaceDivisorData 𝒰 Unit) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) x = 0 := by
  by_contra eva_108
  have hp : 0 < |matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) x| := abs_pos.2 eva_108
  have hn : 0 ≤ isi_100 x := dist_nonneg
  obtain ⟨B, hB, hd⟩ := hT ((|matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) x| / (isi_100 x + 1)) ^ 2) (by positivity)
  have h1 := Mri_100.pairing_le_norm_mul_sqrt T B x
  rw [← subspace_discrepancy_eq_bilinear x B, h B hB, sub_zero] at h1
  have hs : √(Con_101.is_term_conditional_prod T B) < |matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) x| / (isi_100 x + 1) :=
    (Real.sqrt_lt' (by positivity)).2 hd
  have h2 : isi_100 x * (|matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) x| / (isi_100 x + 1)) < |matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) x| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs.le hn]

theorem pairing_zero_of_steps {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h : ∀ S, GeneratedSublattice 𝒰 Unit S → subspace_discrepancy x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.SubspaceDivisorData 𝒰 Unit) :
    matrix_family_bilinear_form x y = 0 := by
  rw [MetricCone.matrix_family_pairing_comm, Mri_100.integrable_and_pairing_eq_integral y x]
  simp [residual_pairing_eq_zero h (hy _), hm]

end Ari_102.PrimeLocalAnalysis
