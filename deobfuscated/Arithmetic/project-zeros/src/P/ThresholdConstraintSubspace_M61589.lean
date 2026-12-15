module

public import P.PairedCoordinateValue_M45825
public import P.LiftChangeIndex_M20150

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisLocalData

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def prime_power_coordinate (E : BlowupSequenceOpenCover L) {ι κ : Type} (eval_sum_elim_eq_algebra_map_mul : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') (k₁ : κ) : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r) :=
  fun o => E.exists_residue_specialization r (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k₁)) o + E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) o

def split_witt_coordinates (E : BlowupSequenceOpenCover L) {ι κ : Type} (eval_sum_elim_eq_algebra_map_mul : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') (k₁ : κ) :
    characteristic_locus → (κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁} → mem_of_coordinate_extension E.w.D (E.P ^ r)) :=
  fun o => (fun k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o, fun b => E.exists_residue_specialization r (SiegelGeometryCoreHypotheses b.1) o)

theorem thr_101 (E : BlowupSequenceOpenCover L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') (infinite_place_bounds_1 : ℕ) (hF : E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses) (r : ℕ)
    (hr : E.P ^ r ∣ q') (h_linIndep_34 : (r : ℝ) ≤ E.Z ^ 3) (k₁ : κ) :
    siegel_uniformization_1 (exi_114 (prime_power_coordinate E eval_sum_elim_eq_algebra_map_mul r X SiegelGeometryCoreHypotheses k₁) (split_witt_coordinates E eval_sum_elim_eq_algebra_map_mul r X SiegelGeometryCoreHypotheses k₁)) ∧
      thi_100 (fun o => E.exists_residue_specialization r (X k₁) o ≠ prime_power_coordinate E eval_sum_elim_eq_algebra_map_mul r X SiegelGeometryCoreHypotheses k₁ o) ≤ E.sc.τ / 32 ∧
      witt_lift_matrix_condition E.w.W (exi_114 (prime_power_coordinate E eval_sum_elim_eq_algebra_map_mul r X SiegelGeometryCoreHypotheses k₁) (split_witt_coordinates E eval_sum_elim_eq_algebra_map_mul r X SiegelGeometryCoreHypotheses k₁)) = E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul (E.P ^ r) X SiegelGeometryCoreHypotheses ∧
      Loc (E.exists_residue_specialization r (X k₁)) ∧
      Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ r))) ≤ E.Z ^ 4 ∧
      Real.log (Fintype.card ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁} → mem_of_coordinate_extension E.w.D (E.P ^ r)))) ≤
        2 * E.Z ^ (infinite_place_bounds_1 + 4) := by
  classical
  have hV := ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF
  set b₀ := eval_sum_elim_eq_algebra_map_mul k₁ with hb₀
  have hρ : ∀ {n : ℕ} (x : mem_of_coordinate_extension E.w.D n) (j : E.w.D),
      com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x) j = (((x j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro n x j
    show (((E.w.is_transcendence_basis_sum_elim 1).repr (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x) j : ℤ) : ZMod (E.P ^ r)) = _
    rw [com_125.Field.exists_uniform_adjoint_residual_bound, Module.Basis.repr_sum_self]
  let φ : mem_of_coordinate_extension E.w.D q' →+ mem_of_coordinate_extension E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hr (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  have hφ : ∀ x : mem_of_coordinate_extension E.w.D q', com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x) = φ x := by
    intro x
    funext j
    rw [hρ]
    show (((x j).val : ℤ) : ZMod (E.P ^ r)) = ZMod.castHom hr (ZMod (E.P ^ r)) (x j)
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  have h_le_8543 : Function.Surjective φ := by
    intro z
    have hs := ZMod.ringHom_surjective (ZMod.castHom hr (ZMod (E.P ^ r)))
    refine ⟨fun j => Classical.choose (hs (z j)), funext fun j => ?_⟩
    exact Classical.choose_spec (hs (z j))
  let h : (ι → mem_of_coordinate_extension E.w.D q') × (κ → mem_of_coordinate_extension E.w.D q) →+
      mem_of_coordinate_extension E.w.D (E.P ^ r) × ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ b₀} → mem_of_coordinate_extension E.w.D (E.P ^ r))) :=
    { toFun := fun z => (com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (z.1 b₀)),
        (z.2, fun b => com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (z.1 b.1))))
      map_zero' := by
        simp only [hφ, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero] <;> rfl
      map_add' := by
        intro z z'
        simp only [hφ, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Prod.mk_add_mk] <;> rfl }
  have h_loc_20222 : Function.Surjective h := by
    rintro ⟨e, a, w⟩
    let g := Function.surjInv h_le_8543
    let filtration_height_data : ι → mem_of_coordinate_extension E.w.D q' := fun b => if hb : b = b₀ then g e else g (w ⟨b, hb⟩)
    refine ⟨(filtration_height_data, a), ?_⟩
    show (com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (filtration_height_data b₀)),
        (a, fun b => com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (filtration_height_data b.1)))) = (e, a, w)
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (filtration_height_data b₀)) = e
      rw [hφ]
      simp only [filtration_height_data, dif_pos rfl]
      exact Function.surjInv_eq h_le_8543 e
    · funext b
      show com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (filtration_height_data b.1)) = w b
      rw [hφ]
      simp only [filtration_height_data, dif_neg b.2]
      exact Function.surjInv_eq h_le_8543 _
  let c : (κ → mem_of_coordinate_extension E.w.D q) → mem_of_coordinate_extension E.w.D (E.P ^ r) := fun a =>
    com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (a k₁))
  let g2 : mem_of_coordinate_extension E.w.D (E.P ^ r) × ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ b₀} → mem_of_coordinate_extension E.w.D (E.P ^ r))) ≃
      mem_of_coordinate_extension E.w.D (E.P ^ r) × ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ b₀} → mem_of_coordinate_extension E.w.D (E.P ^ r))) :=
    { toFun := fun z => (z.1 + c z.2.1, z.2)
      invFun := fun z => (z.1 - c z.2.1, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel _ _) rfl }
  have dedekind_valuation := siegel_uniformization_1.comp hV.1 (prime_condition_of_surjective h h_loc_20222)
  have double_le_scaled_pow := siegel_uniformization_comp_equiv dedekind_valuation g2
  have h_loc_7251 : exi_114 (prime_power_coordinate E eval_sum_elim_eq_algebra_map_mul r X SiegelGeometryCoreHypotheses k₁) (split_witt_coordinates E eval_sum_elim_eq_algebra_map_mul r X SiegelGeometryCoreHypotheses k₁) =
      fun o => g2 (h ((fun b => SiegelGeometryCoreHypotheses b o), fun k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o)) := rfl
  have h_loc_3096 : siegel_uniformization_1 (X k₁) := (joint_iff_marginals_and_independence.1 (siegel_uniformization_fst_of_prod_1 hF.2.2.1)).1 k₁
  have h_le_110 : ∀ (n : ℕ) [NeZero n], Real.log (Fintype.card (mem_of_coordinate_extension E.w.D n)) = Fintype.card E.w.D * Real.log n := by
    intro n _
    rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow, ZMod.card]
  have h_loc_334 : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
  have h_loc_12441 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have h_diff : 0 < E.Z := by linarith [E.number_field_measure_eq]
    rw [← Real.log_pow]
    have hP0 : (0 : ℝ) < E.P := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound)
    refine (Real.log_le_log (pow_pos hP0 _) E.pow_le).trans ?_
    exact (Real.log_le_sub_one_of_pos h_diff).trans (by linarith)
  have submodule_criterion_eq : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ r))) ≤ E.Z ^ 4 := by
    rw [h_le_110, Nat.cast_pow, Real.log_pow]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc (Fintype.card E.w.D : ℝ) * (r * Real.log (E.P : ℝ)) = r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ 3 * E.Z := mul_le_mul h_linIndep_34 h_loc_12441 (mul_nonneg (Nat.cast_nonneg _) h_loc_334)
          (pow_nonneg (by linarith [E.number_field_measure_eq]) 3)
      _ = E.Z ^ 4 := by ring
  refine ⟨by rw [h_loc_7251]; exact double_le_scaled_pow, (hV.2 k₁).2.2 r, ?_, h_loc_3096.1.comp (fun x => com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x)), submodule_criterion_eq, ?_⟩
  ·
    unfold BlowupSequenceOpenCover.coordinate_family_value
    apply valuation_matrix_eq_of_same_fibers
    · intro o o' he
      have hb := congrArg Prod.fst he
      have ha := congrArg Prod.snd he
      refine Prod.ext ?_ (Prod.ext ha ?_)
      · have h1 : E.exists_residue_specialization r (SiegelGeometryCoreHypotheses b₀) o = E.exists_residue_specialization r (SiegelGeometryCoreHypotheses b₀) o' := congrFun hb b₀
        have h2 : E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) o = E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) o' :=
          congrArg (fun z => com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) z)) (congrFun ha k₁)
        show E.exists_residue_specialization r (SiegelGeometryCoreHypotheses b₀) o + E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) o =
          E.exists_residue_specialization r (SiegelGeometryCoreHypotheses b₀) o' + E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) o'
        rw [h1, h2]
      · funext b
        exact congrFun hb b.1
    · intro o o' he
      have hE := congrArg Prod.fst he
      have hA := congrArg (fun z => z.2.1) he
      have hR := congrArg (fun z => z.2.2) he
      refine Prod.ext (funext fun b => ?_) hA
      by_cases hb : b = b₀
      · subst hb
        have h2 : E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) o = E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) o' :=
          congrArg (fun z => com_125.Field.basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) z)) (congrFun hA k₁)
        have hle_121 : E.exists_residue_specialization r (SiegelGeometryCoreHypotheses b₀) o + E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) o =
            E.exists_residue_specialization r (SiegelGeometryCoreHypotheses b₀) o' + E.exists_residue_specialization r (E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k₁) o' := hE
        rw [h2] at hle_121
        exact add_right_cancel hle_121
      · exact congrFun hR ⟨b, hb⟩
  ·
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Fintype.card_fun (α := κ) (β := mem_of_coordinate_extension E.w.D q),
      Fintype.card_fun (α := {b : ι // b ≠ b₀}) (β := mem_of_coordinate_extension E.w.D (E.P ^ r)), Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow]
    have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
    have hq : (Fintype.card κ : ℝ) * Real.log (Fintype.card (mem_of_coordinate_extension E.w.D q)) ≤ E.Z ^ infinite_place_bounds_1 := by
      rw [h_le_110]
      have := hF.2.2.2.2.2.1
      unfold BlowupSequenceOpenCover.galois_weight_bound_3 at this
      linarith [mul_assoc (Fintype.card κ : ℝ) (Fintype.card E.w.D) (Real.log q)]
    have hsub : (Fintype.card {b : ι // b ≠ b₀} : ℝ) ≤ E.Z ^ infinite_place_bounds_1 :=
      (Nat.cast_le.2 (Fintype.card_subtype_le _)).trans hF.2.2.2.1
    have hs : (Fintype.card {b : ι // b ≠ b₀} : ℝ) * Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ r))) ≤
        E.Z ^ (infinite_place_bounds_1 + 4) := by
      rw [pow_add]
      exact mul_le_mul hsub submodule_criterion_eq (Real.log_natCast_nonneg _) (by positivity)
    have h4 : E.Z ^ infinite_place_bounds_1 ≤ E.Z ^ (infinite_place_bounds_1 + 4) := pow_le_pow_right₀ map_zeta_ratio (by omega)
    linarith

end ExtendedRiemannHypothesis_1.GaloisLocalData

end
