module
public import P.ReindexCoordinateFamily_M63944
public import P.PosOfDvdNeZero_M34009
public import P.CastCoordinateFamilyApply_M41251
public import P.UniformCompInjective_M74792
public import P.DifferentialCoverTransform_M59972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_coordinate_divisor_relation (w : FlatUltrafilterModel L) {κ ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) {ω : ℕ} [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω) {s : ℕ}
    (α : κ) (hs : s ∣ Alg_100 (pos α)) (h_loc_20862 : s ∣ ω) (o : characteristic_locus) (j : w.D) :
    (reindex_coordinate_family w X pos W α o j).val % s =
      (ZMod.castHom h_loc_20862 (ZMod s) ((((X (pos α) o j).val : ℕ) : ZMod ω) - W α o j)).val := by
  have e1 : reindex_coordinate_family w X pos W α o j = X (pos α) o j - ((((W α o j).val : ℕ)) : ZMod (Alg_100 (pos α))) := by
    simp [reindex_coordinate_family, translate_coordinates, basis_coordinates_mod, repr_lift_apply, sub_eq_add_neg]
  have key : ∀ {Q : ℕ} [NeZero Q] (h : s ∣ Q) (y : ZMod Q), y.val % s = (ZMod.castHom h (ZMod s) y).val := by
    intro Q _ h y
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [e1, key hs]
  congr 1
  simp only [map_sub, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem galois_weight_reindex_of_injective (w : FlatUltrafilterModel L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)] (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos exists_common_period_mod_ideal : κ → ν)
    (hpos : Function.Injective pos) (hft : Function.Injective exists_common_period_mod_ideal) (hdisj : ∀ α β, pos α ≠ exists_common_period_mod_ideal β) (s : ℕ)
    (hs : ∀ α, s ∣ Alg_100 (pos α) ∧ s ∣ Alg_100 (exists_common_period_mod_ideal α)) [∀ α, NeZero (Alg_100 (pos α) / s)] (ω : ℕ) [NeZero ω]
    (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω) (h_le_2645 : siegel_uniformization_1 (fun o => ((fun γ => X γ o), (fun α => W α o)))) (h_loc_20862 : s ∣ ω) :
    ∃ (X₀ : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal α))) (Z : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 (pos α) / s)),
      siegel_uniformization_1 (fun o => ((fun γ => X γ o), fun α => X₀ α o)) ∧
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S →
        siegel_uniformization_1 (fun o => ((fun α => select_coordinate_families_on_finset w S X₀ (reindex_coordinate_family w X pos W) α o), Z α₀ o))) ∧
      (∀ S : Finset κ, siegel_uniformization_1 (fun o α => select_coordinate_families_on_finset w S X₀ (reindex_coordinate_family w X pos W) α o)) ∧
      ∀ α, thi_100 (fun o => w.conjugate_integer_family 1 (reindex_coordinate_family w X pos W α) o ≠ w.conjugate_integer_family 1 (X₀ α) o + (s : 𝓞 L) * w.conjugate_integer_family 1 (Z α) o) ≤
        Fintype.card w.D * (Alg_100 (exists_common_period_mod_ideal α) : ℝ) / Alg_100 (pos α) := by
  classical
  have hlo_118 : ∀ α, NeZero (Alg_100 (exists_common_period_mod_ideal α) / s) := fun α => ⟨by
    have h1 := (hs α).2
    have hq : 0 < Alg_100 (exists_common_period_mod_ideal α) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hs' : 0 < s := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (NeZero.ne (Alg_100 (exists_common_period_mod_ideal α))) (zero_dvd_iff.mp h1))
    exact (Nat.div_pos (Nat.le_of_dvd hq h1) hs').ne'⟩
  have h_loc_23212 := (uniform_pair_iff (E := fun o γ => X γ o) (E' := fun o α => W α o)).mp h_le_2645
  obtain ⟨h_loc_20584, h_le_4685, h_arg_11441⟩ := h_loc_23212
  obtain ⟨ArithmeticProjectorData, h_loc_7275, h_integrable_31⟩ := exists_independent_subset_rank_bound (∀ α, mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal α) / s))
    (Z := exi_114 (fun o γ => X γ o) (fun o α => W α o)) h_le_2645.1
  have h_le_3251 : Indep ArithmeticProjectorData (fun o γ => X γ o) := h_integrable_31.mono (random_variable_relation_refl _) (observable_relation_prime_power_zero_one _ _)
  have h_loc_13004 : Indep ArithmeticProjectorData (fun o α => W α o) := h_integrable_31.mono (random_variable_relation_refl _) (coordinate_pair_relation _ _)
  have h_loc_15984 : siegel_uniformization_1 (fun o α => X (pos α) o) := PlaceMeasure_11.uniform_comp_injective Alg_100 pos hpos X h_loc_20584
  have h_loc_24996 : observable_relation (fun o α => X (pos α) o) (fun o γ => X γ o) := fun o o' h =>
    funext fun α => congrFun h (pos α)
  have h_loc_15083 : siegel_uniformization_1 (exi_114 (fun o α => X (pos α) o) ArithmeticProjectorData) :=
    uniform_pair_iff.mpr ⟨h_loc_15984, h_loc_7275, (h_le_3251.mono (random_variable_relation_refl _) h_loc_24996).symm⟩
  have h_loc_16245 : Indep (exi_114 ArithmeticProjectorData (fun o γ => X γ o)) (fun o α => W α o) := (Indep.indep_pair_reassoc h_integrable_31 h_arg_11441).1
  have h_loc_15233 : Indep (exi_114 (fun o α => X (pos α) o) ArithmeticProjectorData) (fun o α => W α o) :=
    h_loc_16245.mono (fun o o' h => by
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun α => congrFun h.2 (pos α), h.1⟩) (random_variable_relation_refl _)
  have hTR : siegel_uniformization_1 (exi_114 (fun o α => reindex_coordinate_family w X pos W α o) ArithmeticProjectorData) := by
    have := (Indep.finite_polynomial_system_estimate h_loc_15083 h_loc_15233 (fun v => Equiv.prodCongr
      (Equiv.addRight (fun α => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (Alg_100 (pos α)) (-(exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (v α))))) (Equiv.refl _))).1
    exact this
  obtain ⟨h_loc_23, -, h_arg_13402⟩ := uniform_pair_iff.mp hTR
  have hXZ : siegel_uniformization_1 (exi_114 (fun o α => (extend_residue_coordinates s (reindex_coordinate_family w X pos W α o) (ArithmeticProjectorData o α) : mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal α))))
      (fun o α => (quotient_scale_coordinate s (reindex_coordinate_family w X pos W α o) (ArithmeticProjectorData o α) : mem_of_coordinate_extension w.D (Alg_100 (pos α) / s)))) :=
    PlaceMeasure_11.coordinate_extension_product s (fun α => Alg_100 (pos α)) (fun α => Alg_100 (exists_common_period_mod_ideal α)) hs
      (T := reindex_coordinate_family w X pos W) (R := fun α o => ArithmeticProjectorData o α) hTR
  have h_loc_667 : ∀ S : Finset κ, siegel_uniformization_1 (exi_114 (fun o (a : {α // α ∈ S}) => reindex_coordinate_family w X pos W a o)
      (exi_114 (fun o (a : {α // α ∉ S}) => (extend_residue_coordinates s (reindex_coordinate_family w X pos W a o) (ArithmeticProjectorData o a) : mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal a))))
        (fun o (a : {α // α ∉ S}) =>
          (quotient_scale_coordinate s (reindex_coordinate_family w X pos W a o) (ArithmeticProjectorData o a) : mem_of_coordinate_extension w.D (Alg_100 (pos a) / s))))) := by
    intro S
    have hP : siegel_uniformization_1 (exi_114 (fun o (a : {α // α ∈ S}) => reindex_coordinate_family w X pos W a o)
        (exi_114 (fun o (a : {α // α ∉ S}) => reindex_coordinate_family w X pos W a o) (fun o (a : {α // α ∉ S}) => ArithmeticProjectorData o a))) := by
      let p : ((∀ α, mem_of_coordinate_extension w.D (Alg_100 (pos α))) × (∀ α, mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal α) / s))) →+
          ((∀ a : {α // α ∈ S}, mem_of_coordinate_extension w.D (Alg_100 (pos a))) × ((∀ a : {α // α ∉ S}, mem_of_coordinate_extension w.D (Alg_100 (pos a))) ×
            (∀ a : {α // α ∉ S}, mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal a) / s)))) :=
        { toFun := fun y => (fun a => y.1 a, (fun a => y.1 a, fun a => y.2 a)), map_zero' := rfl,
          map_add' := fun _ _ => rfl }
      have hp : Function.Surjective p := by
        intro z
        refine ⟨(fun α => if h : α ∈ S then z.1 ⟨α, h⟩ else z.2.1 ⟨α, h⟩,
          fun α => if h : α ∈ S then 0 else z.2.2 ⟨α, h⟩), ?_⟩
        refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
        · simp [p, a.2]
        · simp [p, a.2]
        · simp [p, a.2]
      have := hTR.comp (prime_condition_of_surjective p hp)
      exact this
    exact PlaceMeasure_11.coordinate_extension_reindex s (fun a : {α // α ∉ S} => Alg_100 (pos a)) (fun a => Alg_100 (exists_common_period_mod_ideal a))
      (fun a => hs a) (T := fun a o => reindex_coordinate_family w X pos W a o) (R := fun a o => ArithmeticProjectorData o a) _ hP
  refine ⟨fun α o => extend_residue_coordinates s (reindex_coordinate_family w X pos W α o) (ArithmeticProjectorData o α),
    fun α o => quotient_scale_coordinate s (reindex_coordinate_family w X pos W α o) (ArithmeticProjectorData o α), ?_, ?_, ?_, ?_⟩
  ·
    have analytic_compatibility_1 : siegel_uniformization_1 (exi_114 (fun o α => W α o) ArithmeticProjectorData) := uniform_pair_iff.mpr ⟨h_le_4685, h_loc_7275, h_loc_13004.symm⟩
    have h_loc_20853 : Indep (exi_114 (fun o α => W α o) ArithmeticProjectorData) (fun o γ => X γ o) := by
      have h1 : Indep ArithmeticProjectorData (exi_114 (fun o α => W α o) (fun o γ => X γ o)) :=
        h_integrable_31.mono (random_variable_relation_refl _) (fun o o' h => by
          simp only [exi_114, Prod.mk.injEq] at h ⊢
          exact ⟨h.2, h.1⟩)
      exact (Indep.indep_pair_reassoc h1 h_arg_11441.symm).1.mono (fun o o' h => by
        simp only [exi_114, Prod.mk.injEq] at h ⊢
        exact ⟨h.2, h.1⟩) (random_variable_relation_refl _)
    have h_loc_20222 := (Indep.finite_polynomial_system_estimate analytic_compatibility_1 h_loc_20853 (fun x => Equiv.prodCongr
      (Equiv.subLeft (fun α j => ((((x (pos α) j).val : ℕ)) : ZMod ω))) (Equiv.refl _))).2
    have hind : Indep (fun o γ => X γ o)
        (fun o α => (extend_residue_coordinates s (reindex_coordinate_family w X pos W α o) (ArithmeticProjectorData o α) : mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal α)))) := by
      refine (h_loc_20222.mono ?_ (random_variable_relation_refl _)).symm
      intro o o' h
      simp only [exi_114, Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply,
        Prod.mk.injEq] at h
      funext α j
      have h1 : ((((X (pos α) o j).val : ℕ)) : ZMod ω) - W α o j =
          ((((X (pos α) o' j).val : ℕ)) : ZMod ω) - W α o' j := congrFun (congrFun h.1 α) j
      simp only [extend_residue_coordinates]
      rw [residue_coordinate_divisor_relation w X pos W α (hs α).1 h_loc_20862 o j, residue_coordinate_divisor_relation w X pos W α (hs α).1 h_loc_20862 o' j, h1, h.2]
    exact uniform_pair_iff.mpr ⟨h_loc_20584, siegel_uniformization_fst_of_prod_1 hXZ, hind⟩
  · intro S α₀ hα₀
    have hV := h_loc_667 S
    let q : ((∀ a : {α // α ∈ S}, mem_of_coordinate_extension w.D (Alg_100 (pos a))) × ((∀ a : {α // α ∉ S}, mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal a))) ×
        (∀ a : {α // α ∉ S}, mem_of_coordinate_extension w.D (Alg_100 (pos a) / s)))) →+
        (((∀ a : {α // α ∈ S}, mem_of_coordinate_extension w.D (Alg_100 (pos a))) × (∀ a : {α // α ∉ S}, mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal a)))) ×
          mem_of_coordinate_extension w.D (Alg_100 (pos α₀) / s)) :=
      { toFun := fun y => ((y.1, y.2.1), y.2.2 ⟨α₀, hα₀⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z =>
      ⟨(z.1.1, (z.1.2, Pi.single (⟨α₀, hα₀⟩ : {α // α ∉ S}) z.2)), by simp [q]⟩
    have h2 := hV.comp (prime_condition_of_surjective q hq)
    exact PlaceMeasure_11.restricted_coordinates_observable w S (fun α o => extend_residue_coordinates s (reindex_coordinate_family w X pos W α o) (ArithmeticProjectorData o α))
      (reindex_coordinate_family w X pos W) (fun o => quotient_scale_coordinate s (reindex_coordinate_family w X pos W α₀ o) (ArithmeticProjectorData o α₀)) h2
  · intro S
    have hV := h_loc_667 S
    let q : ((∀ a : {α // α ∈ S}, mem_of_coordinate_extension w.D (Alg_100 (pos a))) × ((∀ a : {α // α ∉ S}, mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal a))) ×
        (∀ a : {α // α ∉ S}, mem_of_coordinate_extension w.D (Alg_100 (pos a) / s)))) →+
        ((∀ a : {α // α ∈ S}, mem_of_coordinate_extension w.D (Alg_100 (pos a))) × (∀ a : {α // α ∉ S}, mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal a)))) :=
      { toFun := fun y => (y.1, y.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z => ⟨(z.1, (z.2, 0)), rfl⟩
    have h2 := hV.comp (prime_condition_of_surjective q hq)
    exact PlaceMeasure_11.uniformization_restrict_coordinates w S (fun α o => extend_residue_coordinates s (reindex_coordinate_family w X pos W α o) (ArithmeticProjectorData o α))
      (reindex_coordinate_family w X pos W) h2
  · intro α
    have h_loc_19496 : siegel_uniformization_1 (reindex_coordinate_family w X pos W α) := (joint_iff_marginals_and_independence.mp h_loc_23).1 α
    have h_loc_6942 : siegel_uniformization_1 (fun o => ArithmeticProjectorData o α) := (joint_iff_marginals_and_independence (E := fun α o => ArithmeticProjectorData o α)).mp h_loc_7275 |>.1 α
    have h_loc_87 : Indep (reindex_coordinate_family w X pos W α) (fun o => ArithmeticProjectorData o α) :=
      h_arg_13402.mono (fun o o' h => congrFun h α) (fun o o' h => congrFun h α)
    exact residue_lift_uniformization (w.is_transcendence_basis_sum_elim 1) (hs α).1 (hs α).2 h_loc_19496 h_loc_6942 h_loc_87

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes
