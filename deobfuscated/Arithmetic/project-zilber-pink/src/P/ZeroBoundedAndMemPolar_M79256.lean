module
public import P.FiniteUnionLeSum_M19182
public import P.SumCharacterEqJointCondition_M34807
import P.BoxConeOfObservable_M74056
import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
import P.IndepConstOfLoc_M06101
import P.EntropyLeLogCardOfLoc_M03106
import P.FinsetSumCharacterCongr_M50030
import P.FinitePolynomialSystemEstimate_M25480
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.BoundedParameterSetOfLoc_M68071
import P.PrimePowerLiftConditionReindex_M74183
import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace com_125.Field.Quantitative_1.NumberFieldMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field com_125.Field.Quantitative_1 com_125

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem zero_bounded_and_mem_polar {Γ : Type} (Z : characteristic_locus → Γ) : bou_100 Z (0 : h.W.M.F) ∧ mem_polar_cone_1 (0 : h.W.M.F) :=
  (box_cone_of_observable h Z).zero

theorem pairing_self_eq_norm_sq (x : h.W.M.F) : matrix_family_bilinear_form x x = isi_100 x ^ 2 := by
  unfold matrix_family_bilinear_form
  rw [dist_self]
  ring

theorem bilinear_form_zero_right_2 (x : h.W.M.F) : matrix_family_bilinear_form x 0 = 0 := by
  unfold matrix_family_bilinear_form isi_100
  rw [dist_self]
  ring

theorem independent_polar_pair_bound {Γ₁ Γ₂ : Type} {Z₁ : characteristic_locus → Γ₁} {Z₂ : characteristic_locus → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : bou_100 Z₁ a ∧ mem_polar_cone_1 a) (ha' : bou_100 Z₁ a' ∧ mem_polar_cone_1 a') (hb : bou_100 Z₂ b ∧ mem_polar_cone_1 b) (hb' : bou_100 Z₂ b' ∧ mem_polar_cone_1 b') :
    dist (a ⊞₂ b) (a' ⊞₂ b') ^ 2 = dist a a' ^ 2 + dist b b' ^ 2 ∧
      (a ⊞₂ b) ⊞₂ (a' ⊞₂ b') = (a ⊞₂ a') ⊞₂ (b ⊞₂ b') := by
  have hP : joint_observable_condition fun _ : Unit => exi_114 Z₁ Z₂ := by
    refine ⟨fun _ => Loc.exi_114 hi.1 hi.2.1, fun c => ?_⟩
    rw [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun hω => hω default, fun hω u => by cases u; exact hω⟩
  have hS := joint_observable_of_independent_sum hP (fun _ => hi)
  have huniv : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by
    ext x
    cases x <;> simp
  have eva_108 : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  have key := dist_character_sum_le_1 h hS (x := Sum.elim (fun _ => a) (fun _ => b))
    (x' := Sum.elim (fun _ => a') (fun _ => b')) (fun k => by cases k; exacts [ha, hb])
    (fun k => by cases k; exacts [ha', hb'])
  rw [huniv] at key
  simp only [PrimeIndexedMeasures.sum_pair_eq_binary_sum eva_108, Finset.sum_pair eva_108, Sum.elim_inl, Sum.elim_inr] at key
  exact key

theorem independent_polar_cone_estimate {Γ₁ Γ₂ : Type} {Z₁ : characteristic_locus → Γ₁} {Z₂ : characteristic_locus → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : bou_100 Z₁ a ∧ mem_polar_cone_1 a) (ha' : bou_100 Z₁ a' ∧ mem_polar_cone_1 a') (hb : bou_100 Z₂ b ∧ mem_polar_cone_1 b) (hb' : bou_100 Z₂ b' ∧ mem_polar_cone_1 b') :
    matrix_family_bilinear_form (a ⊞₂ b) (a' ⊞₂ b') = matrix_family_bilinear_form a a' + matrix_family_bilinear_form b b' := by
  have h1 := (independent_polar_pair_bound h hi ha ha' hb hb').1
  have h2 := (independent_polar_pair_bound h hi ha (zero_bounded_and_mem_polar h Z₁) hb (zero_bounded_and_mem_polar h Z₂)).1
  have h3 := (independent_polar_pair_bound h hi ha' (zero_bounded_and_mem_polar h Z₁) hb' (zero_bounded_and_mem_polar h Z₂)).1
  simp only [box_zero_eq_top] at h2 h3
  simp only [matrix_family_bilinear_form, isi_100]
  rw [h1, h2, h3]
  ring

theorem joint_polar_observable_bound {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k} (hX : joint_observable_condition h_loc_24608)
    (a b : κ → h.W.M.F) (ha : ∀ k, bou_100 (h_loc_24608 k) (a k) ∧ mem_polar_cone_1 (a k)) (hb : ∀ k, bou_100 (h_loc_24608 k) (b k) ∧ mem_polar_cone_1 (b k)) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ a) (prime_power_fiber_scaling_finset_sum Finset.univ b) = ∑ k, matrix_family_bilinear_form (a k) (b k) := by
  have hz : prime_power_fiber_scaling_finset_sum Finset.univ (fun _ : κ => (0 : h.W.M.F)) = 0 := by
    unfold prime_power_fiber_scaling_finset_sum
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih, box_zero_eq_top]
  have h0 : ∀ k, bou_100 (h_loc_24608 k) (0 : h.W.M.F) ∧ mem_polar_cone_1 (0 : h.W.M.F) := fun k => zero_bounded_and_mem_polar h (h_loc_24608 k)
  have h1 := dist_sum_sq_eq_sum h hX a b ha hb
  have h2 := dist_sum_sq_eq_sum h hX a (fun _ => 0) ha h0
  have h3 := dist_sum_sq_eq_sum h hX b (fun _ => 0) hb h0
  rw [hz] at h2 h3
  simp only [matrix_family_bilinear_form, isi_100]
  rw [h1, h2, h3, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end com_125.Field.Quantitative_1.NumberFieldMeasure_1

namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field com_125

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

variable {sc : RationalUltrascale} {κ : Type} [Fintype κ] [DecidableEq κ] {M : κ → ℕ} [∀ k, NeZero (M k)]
  {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ k, w.scaled_measure_family sc (M k) (a k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
  [∀ k, DecidableEq (Θ k)] (X : ∀ k, characteristic_locus → mem_of_coordinate_extension w.D (M k)) (V : ∀ k, characteristic_locus → Θ k) {Δ : Type} (Z : characteristic_locus → Δ)
  (S : w.W.M.F)

theorem FlatUltrafilterModel.joint_coordinate_bounded_and_polar (hX : ∀ k, siegel_uniformization_1 (X k)) :
    (∀ k, bou_100 (X k) (w.coordinate_measure (J k) (X k)) ∧ mem_polar_cone_1 (w.coordinate_measure (J k) (X k))) ∧
      bou_100 (fun o k => X k o) (w.joint_coordinate_element J X) ∧ mem_polar_cone_1 (w.joint_coordinate_element J X) := by
  have hk : ∀ k, bou_100 (X k) (w.coordinate_measure (J k) (X k)) ∧ mem_polar_cone_1 (w.coordinate_measure (J k) (X k)) := fun k =>
    (box_cone_of_observable w.toMaskedCoefficientBounds (X k)).prime_power_fiber_scaling_finset_sum fun τ' _ =>
      ⟨(FlatUltrafilterModel.EquivariantApproximation.equivariant_filtration_assignment_of_approx w (J k τ').toEquivariantApproximation).eqv.exists_base_coordinates_of_galois_stable_line (hX k),
        (FlatUltrafilterModel.EquivariantApproximation.equivariant_filtration_assignment_of_approx w (J k τ').toEquivariantApproximation).preserved_under_nonneg_shift _ (hX k)⟩
  exact ⟨hk, (box_cone_of_observable w.toMaskedCoefficientBounds (fun o k => X k o)).prime_power_fiber_scaling_finset_sum fun k _ =>
    ⟨(hk k).1.mono fun ω ω' hω => congrFun hω k, (hk k).2⟩⟩

theorem FlatUltrafilterModel.joint_coordinate_cone_membership (h_loc_2253 : siegel_uniformization_1 fun o k => (X k o, V k o)) :
    (bou_100 (fun o k => (X k o, V k o)) (w.joint_coordinate_element J X) ∧ mem_polar_cone_1 (w.joint_coordinate_element J X)) ∧
      (bou_100 (fun o k => (X k o, V k o)) (witt_lift_matrix_condition w.W fun o k => V k o) ∧ mem_polar_cone_1 (witt_lift_matrix_condition w.W fun o k => V k o)) ∧
      Indep (fun o k => X k o) (fun o k => V k o) ∧
      (bou_100 (fun o k => X k o) (w.joint_coordinate_element J X) ∧ mem_polar_cone_1 (w.joint_coordinate_element J X)) ∧
      (bou_100 (fun o k => V k o) (witt_lift_matrix_condition w.W fun o k => V k o) ∧ mem_polar_cone_1 (witt_lift_matrix_condition w.W fun o k => V k o)) ∧
      Loc (fun o k => V k o) := by
  obtain ⟨hU, hE⟩ := joint_iff_marginals_and_independence.mp h_loc_2253
  have h_loc_3096 : ∀ k, siegel_uniformization_1 (X k) := fun k => FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := X k) (E' := V k) (hU k)
  have hy := (w.joint_coordinate_bounded_and_polar J X h_loc_3096).2
  have h_loc_12507 : observable_relation (fun o k => X k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.fst (congrFun hω k)
  have h_le_2823 : observable_relation (fun o k => V k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.snd (congrFun hω k)
  have h_loc_21044 : Loc (fun o k => V k o) := Loc.smooth_curve_pair_function h_loc_2253.1 h_le_2823
  have h_le_6571 : bou_100 (fun o k => V k o) (witt_lift_matrix_condition w.W fun o k => V k o) ∧ mem_polar_cone_1 (witt_lift_matrix_condition w.W fun o k => V k o) :=
    ⟨bounded_parameter_set_of_loc h_loc_21044, mem_polar_cone_of_local h_loc_21044⟩
  have hind : Indep (fun o k => X k o) (fun o k => V k o) :=
    indep_pi_of_coordinatewise_1 hE (A := X) (B := V) (fun k ω ω' hω => congrArg Prod.fst hω)
      (fun k ω ω' hω => congrArg Prod.snd hω) (fun k => siegel_uniformization_1.alg_100 (E := X k) (E' := V k) (hU k))
  exact ⟨⟨hy.1.mono h_loc_12507, hy.2⟩, ⟨h_le_6571.1.mono h_le_2823, h_le_6571.2⟩, hind, hy, h_le_6571, h_loc_21044⟩

theorem FlatUltrafilterModel.joint_coordinate_add_commute (h_loc_2253 : siegel_uniformization_1 fun o k => (X k o, V k o)) (int_109 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : mem_polar_cone_1 S ∧ bou_100 Z S) :
    (w.joint_coordinate_element J X ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o)) ⊞₂ S = (w.joint_coordinate_element J X ⊞₂ S) ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o) := by
  obtain ⟨hyA, h_arg_2916, -⟩ := w.joint_coordinate_cone_membership J X V h_loc_2253
  have key := (NumberFieldMeasure_1.independent_polar_pair_bound w.toMaskedCoefficientBounds int_109 hyA h_arg_2916 ⟨hS.2, hS.1⟩ (NumberFieldMeasure_1.zero_bounded_and_mem_polar w.toMaskedCoefficientBounds Z)).2
  simp only [box_zero_eq_top] at key
  exact key.symm

theorem FlatUltrafilterModel.coordinate_measure_comparison (h_loc_2253 : siegel_uniformization_1 fun o k => (X k o, V k o)) (int_109 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : mem_polar_cone_1 S ∧ bou_100 Z S) (N₀ : ℕ) {θ : ℝ}
    (hθ : ∀ k, matrix_family_bilinear_form (w.coordinate_measure (J k) (X k)) (witt_lift_matrix_condition w.W (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o))) ≤ θ) :
    matrix_family_bilinear_form ((w.joint_coordinate_element J X ⊞₂ S) ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o))
             (witt_lift_matrix_condition w.W (fun o k => (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o), V k o))) ≤
      ∑ k, Real.log (Fintype.card (Θ k)) + Fintype.card κ * θ := by
  rw [← w.joint_coordinate_add_commute J X V Z S h_loc_2253 int_109 hS]
  obtain ⟨hU, hE⟩ := joint_iff_marginals_and_independence.mp h_loc_2253
  have h_loc_3096 : ∀ k, siegel_uniformization_1 (X k) := fun k => FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := X k) (E' := V k) (hU k)
  have h_loc_9664 : ∀ k, Indep (X k) (V k) := fun k => siegel_uniformization_1.alg_100 (E := X k) (E' := V k) (hU k)
  have h_loc_16168 := (w.joint_coordinate_bounded_and_polar J X h_loc_3096).1
  obtain ⟨hyA, h_arg_2916, -⟩ := w.joint_coordinate_cone_membership J X V h_loc_2253
  have hiv : ∀ k, observable_relation (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o)) (X k) := fun k ω ω' hω => by
    simp only [FlatUltrafilterModel.conjugate_integer_family, hω]
  have h_loc_379 : ∀ k, observable_relation (exi_114 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o)) (V k))
      (fun o => (X k o, V k o)) := fun k ω ω' hω => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hω
    exact Prod.ext (hiv k ω ω' h1) h2
  have h_loc_15241 : ∀ k, observable_relation (V k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.snd hω
  have hXE : ∀ k, observable_relation (X k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.fst hω
  have hLE : ∀ k, Loc (fun o => (X k o, V k o)) := fun k => (hU k).1
  have h_loc_21044 : ∀ k, Loc (V k) := fun k => Loc.smooth_curve_pair_function (hLE k) (h_loc_15241 k)
  have h_loc_21774 : ∀ k, Loc (exi_114 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o)) (V k)) := fun k =>
    Loc.smooth_curve_pair_function (hLE k) (h_loc_379 k)
  have h_loc_23854 : ∀ k, Loc (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o)) := fun k => Loc.smooth_curve_pair_function (h_loc_3096 k).1 (hiv k)
  have h_linIndep_46 : joint_observable_condition V := joint_observable_of_pointwise hE h_loc_15241
  have h_loc_19724 : joint_observable_condition fun k => exi_114 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o)) (V k) :=
    joint_observable_of_pointwise hE h_loc_379
  have h_le_6571 : witt_lift_matrix_condition w.W (fun o k => V k o) = prime_power_fiber_scaling_finset_sum Finset.univ fun k => witt_lift_matrix_condition w.W (V k) :=
    (sum_character_eq_joint_condition w.toMaskedCoefficientBounds h_linIndep_46 h_loc_21044).symm
  have hF' : witt_lift_matrix_condition w.W (fun o k => (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o), V k o)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k => witt_lift_matrix_condition w.W (exi_114 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o)) (V k)) :=
    (sum_character_eq_joint_condition w.toMaskedCoefficientBounds h_loc_19724 h_loc_21774).symm
  have h_loc_17229 : ∀ k, bou_100 (fun o => (X k o, V k o)) (w.coordinate_measure (J k) (X k)) ∧ mem_polar_cone_1 (w.coordinate_measure (J k) (X k)) := fun k =>
    ⟨(h_loc_16168 k).1.mono (hXE k), (h_loc_16168 k).2⟩
  have h_le_3177 : ∀ k, bou_100 (fun o => (X k o, V k o)) (witt_lift_matrix_condition w.W (V k)) ∧ mem_polar_cone_1 (witt_lift_matrix_condition w.W (V k)) := fun k =>
    ⟨(bounded_parameter_set_of_loc (h_loc_21044 k)).mono (h_loc_15241 k), mem_polar_cone_of_local (h_loc_21044 k)⟩
  have hP : w.joint_coordinate_element J X ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k => w.coordinate_measure (J k) (X k) ⊞₂ witt_lift_matrix_condition w.W (V k) := by
    rw [h_le_6571]
    exact sum_character_add w.toMaskedCoefficientBounds hE _ _ h_loc_17229 h_le_3177
  have hPc : bou_100 (fun o k => (X k o, V k o)) (w.joint_coordinate_element J X ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o)) ∧
      mem_polar_cone_1 (w.joint_coordinate_element J X ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o)) :=
    (box_cone_of_observable w.toMaskedCoefficientBounds _).box _ hyA _ h_arg_2916
  have h_lt_424 : Loc (fun o k => (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o), V k o)) :=
    Loc.smooth_curve_pair_function h_loc_2253.1 fun ω ω' hω => funext fun k => h_loc_379 k ω ω' (congrFun hω k)
  have h_cont_98 : bou_100 (fun o k => (X k o, V k o)) (witt_lift_matrix_condition w.W (fun o k => (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o), V k o))) ∧
      mem_polar_cone_1 (witt_lift_matrix_condition w.W (fun o k => (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o), V k o))) :=
    ⟨(bounded_parameter_set_of_loc h_lt_424).mono fun ω ω' hω => funext fun k => h_loc_379 k ω ω' (congrFun hω k), mem_polar_cone_of_local h_lt_424⟩
  have e1 := NumberFieldMeasure_1.independent_polar_cone_estimate w.toMaskedCoefficientBounds int_109 hPc h_cont_98 ⟨hS.2, hS.1⟩ (NumberFieldMeasure_1.zero_bounded_and_mem_polar w.toMaskedCoefficientBounds Z)
  rw [box_zero_eq_top, NumberFieldMeasure_1.bilinear_form_zero_right_2, add_zero] at e1
  rw [e1, hP, hF']
  have h_loc_22238 : ∀ k, bou_100 (fun o => (X k o, V k o))
      (witt_lift_matrix_condition w.W (exi_114 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o)) (V k))) ∧
      mem_polar_cone_1 (witt_lift_matrix_condition w.W (exi_114 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o)) (V k))) := fun k =>
    ⟨(bounded_parameter_set_of_loc (h_loc_21774 k)).mono (h_loc_379 k), mem_polar_cone_of_local (h_loc_21774 k)⟩
  rw [NumberFieldMeasure_1.joint_polar_observable_bound w.toMaskedCoefficientBounds hE _ _ (fun k => (box_cone_of_observable w.toMaskedCoefficientBounds _).box _ (h_loc_17229 k) _ (h_le_3177 k))
    h_loc_22238]
  have hk : ∀ k, matrix_family_bilinear_form (w.coordinate_measure (J k) (X k) ⊞₂ witt_lift_matrix_condition w.W (V k))
      (witt_lift_matrix_condition w.W (exi_114 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o)) (V k))) ≤
      θ + Real.log (Fintype.card (Θ k)) := by
    intro k
    have h_loc_23753 : Indep (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (w.conjugate_integer_family 1 (X k) o)) (V k) :=
      (h_loc_9664 k).mono (hiv k) fun _ _ h => h
    rw [(independent_sum_and_orthogonality (W := w.W) h_loc_23753).1]
    rw [NumberFieldMeasure_1.independent_polar_cone_estimate w.toMaskedCoefficientBounds (h_loc_9664 k) (h_loc_16168 k) ⟨bounded_parameter_set_of_loc (h_loc_23854 k) |>.mono (hiv k), mem_polar_cone_of_local (h_loc_23854 k)⟩
      ⟨bounded_parameter_set_of_loc (h_loc_21044 k), mem_polar_cone_of_local (h_loc_21044 k)⟩ ⟨bounded_parameter_set_of_loc (h_loc_21044 k), mem_polar_cone_of_local (h_loc_21044 k)⟩]
    rw [NumberFieldMeasure_1.pairing_self_eq_norm_sq, local_value_sq_eq (h_loc_21044 k)]
    exact add_le_add (hθ k) (com_125.entropy_le_log_card_of_loc (h_loc_21044 k))
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem FlatUltrafilterModel.joint_coordinate_norm_sq (h_loc_2253 : siegel_uniformization_1 fun o k => (X k o, V k o)) (int_109 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : mem_polar_cone_1 S ∧ bou_100 Z S) :
    isi_100 ((w.joint_coordinate_element J X ⊞₂ S) ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o)) ^ 2 =
      isi_100 (w.joint_coordinate_element J X) ^ 2 + isi_100 S ^ 2 + H (fun o k => V k o) := by
  rw [← w.joint_coordinate_add_commute J X V Z S h_loc_2253 int_109 hS]
  obtain ⟨hyA, h_arg_2916, hind, h_loc_20036, h_arg_9325, h_loc_21044⟩ := w.joint_coordinate_cone_membership J X V h_loc_2253
  have hPc : bou_100 (fun o k => (X k o, V k o)) (w.joint_coordinate_element J X ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o)) ∧
      mem_polar_cone_1 (w.joint_coordinate_element J X ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o)) :=
    (box_cone_of_observable w.toMaskedCoefficientBounds _).box _ hyA _ h_arg_2916
  have e1 := NumberFieldMeasure_1.independent_polar_cone_estimate w.toMaskedCoefficientBounds int_109 hPc hPc ⟨hS.2, hS.1⟩ ⟨hS.2, hS.1⟩
  have e2 := NumberFieldMeasure_1.independent_polar_cone_estimate w.toMaskedCoefficientBounds hind h_loc_20036 h_loc_20036 h_arg_9325 h_arg_9325
  simp only [NumberFieldMeasure_1.pairing_self_eq_norm_sq] at e1 e2
  rw [e1, e2, local_value_sq_eq h_loc_21044]
  ring

theorem FlatUltrafilterModel.joint_coordinate_add (h_loc_2253 : siegel_uniformization_1 fun o k => (X k o, V k o)) (int_109 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : mem_polar_cone_1 S ∧ bou_100 Z S) :
    (w.joint_coordinate_element J X ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o)) ⊞₂ S = (w.joint_coordinate_element J X ⊞₂ S) ⊞₂ witt_lift_matrix_condition w.W (fun o k => V k o) :=
  w.joint_coordinate_add_commute J X V Z S h_loc_2253 int_109 hS

end com_125.Field.Quantitative_1

