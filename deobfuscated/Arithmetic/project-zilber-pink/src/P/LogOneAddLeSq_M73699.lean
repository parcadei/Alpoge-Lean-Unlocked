module
public import P.ArithmeticMeasureData_M68006
public import P.IndependentSumMatrixEstimate_M26059
public import P.ExistsBallDataThreshold_M73529
public import P.SwapIntegerIndices_M55294
public import P.UniformCompInjective_M74792
public import P.DistinctCoordinateModuliAux_M12049

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolume

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

theorem log_one_add_le_sq_3 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have adj_101 : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos adj_101
  push_cast at h2
  nlinarith

theorem siegel_uniformization_rotate {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {Z : characteristic_locus → (A × B) × C} (h : siegel_uniformization_1 Z) :
    siegel_uniformization_1 (fun o => ((Z o).2, (Z o).1.1, (Z o).1.2)) := by
  let e : (A × B) × C ≃ C × A × B :=
    { toFun := fun s => (s.2, s.1.1, s.1.2)
      invFun := fun s => ((s.2.1, s.2.2), s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv h e

theorem finite_box_estimate {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [AddGroup A] {Z : characteristic_locus → (A × B) × C}
    (h : siegel_uniformization_1 Z) (f : B → A) : siegel_uniformization_1 (exi_114 (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) := by
  let e : (A × B) × C ≃ (A × C) × B :=
    { toFun := fun s => ((s.1.1 + f s.1.2, s.2), s.1.2)
      invFun := fun s => ((s.1.1 - f s.2, s.2), s.1.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have h2 : siegel_uniformization_1 (exi_114 (exi_114 (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) (fun o => (Z o).1.2)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h e
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h2

variable {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

def exists_real_pair_transform_1 (pos : κ → ν) (α₀ : κ) (y : ν) : Option (Option {α // α ≠ α₀}) → ν :=
  fun β => β.elim y fun β' => β'.elim (pos α₀) fun α => pos α.1

theorem injective_update_of_not_mem_range_2 {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ} {y : ν} (hy : y ∉ Set.range pos) :
    Function.Injective (exists_real_pair_transform_1 pos α₀ y) := by
  intro β β' h
  rcases β with _ | _ | a <;> rcases β' with _ | _ | b <;> (try simp only [exists_real_pair_transform_1, Option.elim] at h)
  all_goals first
    | rfl
    | exact absurd (Set.mem_range.mpr ⟨_, h.symm⟩) hy
    | exact absurd (Set.mem_range.mpr ⟨_, h⟩) hy
    | exact absurd (hpos h) (Ne.symm b.2)
    | exact absurd (hpos h) a.2
    | exact congrArg (fun z => some (some z)) (Subtype.ext (hpos h))

theorem uniformization_extend_coordinate (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)] {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ}
    {y : ν} (hy : y ∉ Set.range pos) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension D (Alg_100 γ)) (h : siegel_uniformization_1 (fun o γ => X γ o)) :
    siegel_uniformization_1 (fun o => ((X (pos α₀) o, X y o), fun α : {α // α ≠ α₀} => X (pos α.1) o)) := by
  have h1 := com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_11.uniform_comp_injective Alg_100 (exists_real_pair_transform_1 pos α₀ y) (injective_update_of_not_mem_range_2 hpos hy) X h
  let e : (∀ β, mem_of_coordinate_extension D (Alg_100 (exists_real_pair_transform_1 pos α₀ y β))) ≃
      ((mem_of_coordinate_extension D (Alg_100 (pos α₀)) × mem_of_coordinate_extension D (Alg_100 y)) × ∀ α : {α // α ≠ α₀}, mem_of_coordinate_extension D (Alg_100 (pos α.1))) :=
    { toFun := fun t => ((t (some none), t none), fun α => t (some (some α)))
      invFun := fun s β => match β with
        | none => s.1.2
        | some none => s.1.1
        | some (some α) => s.2 α
      left_inv := fun t => by funext β; rcases β with _ | _ | a <;> rfl
      right_inv := fun _ => rfl }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv h1 e

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolume

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArithmeticMeasureData.exists_uniform_galois_threshold (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'),
    ∀ (h_arg_11765 : L ≃ₐ[ℚ] L) (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765) (q : ℕ), 2 * ultrascale_ball_index sc g ≤ q →
      (w.res p).valuation_neighborhood_condition has_normalized_inverse_data.E.cur.D.exi_107 OnePoint.infty q ≤ has_normalized_inverse_data.E.measure_scale_4 (6 * has_normalized_inverse_data.E.residue_measure_scale * √sc.T) := by
  obtain ⟨c₂, hc₂⟩ := exists_uniform_ball_threshold_1 hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF _ w sc g measure_eq_2 σ p κ h_arg_9567 h_loc_9719 K ν h_arg_2223 h_arg_3427 Alg_100 polynomial_size_bound_of_real_parameter a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' I h_arg_11765 has_normalized_inverse_data q hq
  have hx0 : pos α₀ = x := I.pos_base_eq
  subst hx0
  have h_loc_22210 : 100 ≤ sc.T := by
    rw [K.T_eq]
    have h := K.hundred_le_parameter
    calc (100 : ℝ) ≤ measure_eq_2 := h
      _ ≤ measure_eq_2 ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
  have adj_101 : 0 < sc.T := by linarith
  have hC : 1 < Fintype.card has_normalized_inverse_data.C := by
    have eva_108 : RingHom.ker p.1.ι ≠ ⊤ := RingHom.ker_ne_top _
    haveI : Nontrivial (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr eva_108
    have hpos : 0 < Fintype.card has_normalized_inverse_data.C := Fintype.card_pos_iff.mpr ⟨has_normalized_inverse_data.D.c₀⟩
    have h1 := has_normalized_inverse_data.D.card_eq
    haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker p.1.ι)
    omega
  obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card hC has_normalized_inverse_data.D.c₀
  have hu : p.1.ι (has_normalized_inverse_data.D.ul w₀) ≠ 0 := by
    intro h0
    have hτ : has_normalized_inverse_data.E.integer_index_set.τ = σ := has_normalized_inverse_data.hE.1
    have key : p.1.ι (has_normalized_inverse_data.E.integer_index_set.τ • has_normalized_inverse_data.E.ul w₀) = p.1.ι (has_normalized_inverse_data.E.integer_index_set.τ • has_normalized_inverse_data.E.ul has_normalized_inverse_data.E.c₀) := by
      rw [hτ, K.frob, K.frob, has_normalized_inverse_data.E.vanishes_at_base, has_normalized_inverse_data.measure_identity_1, h0, map_zero]
    have := has_normalized_inverse_data.E.inj key
    rw [has_normalized_inverse_data.arithmetic_measure_identity] at this
    exact hw₀ this
  have hh : Real.log (1 + NumberField.house ((has_normalized_inverse_data.D.ul w₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    NumberFieldVolume.log_one_add_le_sq_3 h_loc_22210 (NumberField.house_nonneg _) (has_normalized_inverse_data.D.norm_embedding_le_mul_height_of_ne_zero w₀)
  have hDX : has_normalized_inverse_data.D.integer_index_set.X = X (pos α₀) := has_normalized_inverse_data.hD.2.2.1
  have h_loc_1524 : has_normalized_inverse_data.D.integer_index_set.U (.inr ()) = X y := has_normalized_inverse_data.hD.2.2.2.2.2.1
  have h_loc_16937 : has_normalized_inverse_data.E.integer_index_set.X = X (pos α₀) := has_normalized_inverse_data.hE.2.2.1
  have hT := NumberFieldVolume.uniformization_extend_coordinate Alg_100 I.indicator_injective_1 (α₀ := α₀) I.not_mem_range_pos X I.eventually_norm_sub_fderiv_le_second_variable
  have h_loc_369 : siegel_uniformization_1 (fun o => ((fun α : {α // α ≠ α₀} => Function.update X (pos α₀) (has_normalized_inverse_data.D.complex_vector_action w₀) (pos α.1) o),
      has_normalized_inverse_data.D.integer_index_set.X o, has_normalized_inverse_data.D.Y o)) := by
    have h := NumberFieldVolume.siegel_uniformization_rotate hT
    have e1 : ∀ α : {α // α ≠ α₀}, Function.update X (pos α₀) (has_normalized_inverse_data.D.complex_vector_action w₀) (pos α.1) = X (pos α.1) :=
      fun α => Function.update_of_ne (I.indicator_injective_1.ne α.2) _ _
    simp only [e1, ResidueMeasureParameters.Y, hDX, h_loc_1524]
    exact h
  have h_loc_22833 : siegel_uniformization_1 (fun t α => Function.update X (pos α₀) (has_normalized_inverse_data.D.complex_vector_action w₀) (pos α) t) := by
    have hb := NumberFieldVolume.finite_box_estimate hT
      (fun b => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (Alg_100 (pos α₀)) (has_normalized_inverse_data.D.ul w₀ * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) b))
    have h_loc_5661 : has_normalized_inverse_data.D.complex_vector_action w₀ = fun o => X (pos α₀) o + basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (Alg_100 (pos α₀)) (has_normalized_inverse_data.D.ul w₀ * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X y o)) := by
      funext o
      simp only [ResidueMeasureParameters.complex_vector_action, ResidueMeasureParameters.Y, hDX, h_loc_1524]
      rfl
    have hb' : siegel_uniformization_1 (exi_114 (has_normalized_inverse_data.D.complex_vector_action w₀) (GaloisAction_12.omit_coordinate (fun α => X (pos α)) α₀)) := by
      rw [h_loc_5661]; exact hb
    have h2 := GaloisAction_12.siegel_uniformization_update (fun α => X (pos α)) α₀ hb'
    have h_loc_24996 := Function.update_comp_eq_of_injective' X I.indicator_injective_1 α₀ (has_normalized_inverse_data.D.complex_vector_action w₀)
    have he : (fun t α => Function.update X (pos α₀) (has_normalized_inverse_data.D.complex_vector_action w₀) (pos α) t) =
        fun t α => Function.update (fun i => X (pos i)) α₀ (has_normalized_inverse_data.D.complex_vector_action w₀) α t := by
      funext t α; exact congrFun (congrFun h_loc_24996 α) t
    rw [he]; exact h2
  have hus : has_normalized_inverse_data.common_quadratic_bound w₀ = K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds fun α => I.ok.2 (pos α))
      (fun α => Function.update X (pos α₀) (has_normalized_inverse_data.D.complex_vector_action w₀) (pos α)) := has_normalized_inverse_data.exists_ad_nilpotent_eigenvector _ h_loc_22833
  have hfo := hc₂ c ((le_max_left _ _).trans hc) cF w sc g measure_eq_2 σ p κ K α₀ (fun α => Alg_100 (pos α))
    (K.small_range_sequence_of_bounds fun α => I.ok.2 (pos α)) I.family_differential_data (fun α => Function.update X (pos α₀) (has_normalized_inverse_data.D.complex_vector_action w₀) (pos α))
    (Alg_100 y) has_normalized_inverse_data.D.integer_index_set.X has_normalized_inverse_data.D.Y I.differential_point (by exact_mod_cast I.ratio) h_loc_369 (has_normalized_inverse_data.D.ul w₀) hu hh
    (by show Function.update X (pos α₀) (has_normalized_inverse_data.D.complex_vector_action w₀) (pos α₀) = _; rw [Function.update_self]; rfl)
  have hθ : matrix_family_bilinear_form (w.map_105 p (has_normalized_inverse_data.common_quadratic_bound w₀)) (has_normalized_inverse_data.E.ControlledFiberMap has_normalized_inverse_data.E.integer_index_set.X) ≤ 6 * has_normalized_inverse_data.E.residue_measure_scale * √sc.T := by
    rw [hus, h_loc_16937, ← hDX]
    exact hfo
  have hθ₀ : 0 ≤ 6 * has_normalized_inverse_data.E.residue_measure_scale * √sc.T := by
    have h_loc_102 := zpow_nonneg adj_101.le (-9 : ℤ)
    unfold ResidueMeasureParameters.residue_measure_scale
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h_loc_102)) (Real.sqrt_nonneg _)
  obtain ⟨V₀, h_ne_zero_1096, hpr, hxn⟩ := has_normalized_inverse_data.action_quadratic_bound w₀
  have h_loc_18042 : thi_100 (fun o => V₀ o ≠ has_normalized_inverse_data.E.integer_index_set.V none o + has_normalized_inverse_data.E.ul w₀ * has_normalized_inverse_data.E.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4 := by
    rw [has_normalized_inverse_data.measure_identity_1]; exact hpr
  exact has_normalized_inverse_data.E.galois_approximation_of_index_set w₀ V₀ h_ne_zero_1096 h_loc_18042 (has_normalized_inverse_data.common_quadratic_bound w₀) hxn _ hθ₀ hθ q hq

end com_125.Field.Quantitative_1.subspace_bound_condition
