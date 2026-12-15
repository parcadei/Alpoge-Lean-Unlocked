module
public import P.FiniteGroupCoordinateComparison_M87540
public import P.DifferentialCoverTransform_M59972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FieldEmbeddingMeasure

theorem map_eq_of_basis_coordinates_eq {O K : Type} [CommRing O] [CommRing K] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)
    (ι : O →+* K) {q : ℕ} (hq : (q : O) ∈ RingHom.ker ι) {s t : O} (h : basis_coordinates_mod b q s = basis_coordinates_mod b q t) : ι s = ι t := by
  have h0 : basis_coordinates_mod b q (s - t) = 0 := by
    rw [← coordinates_eq_basis_mod, map_sub, coordinates_eq_basis_mod, coordinates_eq_basis_mod, h, sub_self]
  rw [coordinates_mod_eq_zero_iff] at h0
  have hle : Ideal.span {(q : O)} ≤ RingHom.ker ι := (Ideal.span_singleton_le_iff_mem _).2 hq
  have h1 := hle h0
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at h1

theorem place_index_dvd_of_differential {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) {N : ℕ} (h : K.RelativeDifferentialPointData N) :
    place_index p ∣ N := by
  obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := K.log_terms_le_fractional_powers
  have hT : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ (by linarith [K.hundred_le_parameter])
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have h_mem_2083 : (100 : ℝ) ≤ g.β * measure_eq_2 := by nlinarith [K.hundred_le_parameter]
  have h_loc_18083 : (100 : ℝ) ^ 3 ≤ (g.β * measure_eq_2) ^ 3 := pow_le_pow_left₀ (by norm_num) h_mem_2083 3
  obtain ⟨k, hk⟩ := K.exists_place_index_pow
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    have := K.scaled_beta_cube_le_gamma
    rw [hk, pow_zero, Nat.cast_one] at this
    linarith
  have h_loc_7445 : place_index p ∣ K.Γ := hk ▸ dvd_pow_self _ matrix_comparison_of_local_data
  exact h_loc_7445.trans ((dvd_pow_self _ two_ne_zero).trans h.2.1)

theorem relative_differential_card_bound {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) {N : ℕ} (h : K.RelativeDifferentialPointData N) :
    ((N : ℕ) : 𝓞 L) ∈ RingHom.ker p.1.ι := by
  obtain ⟨m, hm⟩ := place_index_dvd_of_differential K h
  rw [hm, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (prime_mem_ker p.1.ι)

end FieldEmbeddingMeasure

open FieldEmbeddingMeasure in
theorem differential_coordinate_bound {c cF : ℕ} {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (α₀ : κ) (N : κ → ℕ)
    [∀ α, NeZero (N α)] (h_le_8100 : ∀ α, K.RelativeDifferentialPointData (N α)) (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (h_arg_7831 : ℕ) [NeZero h_arg_7831]
    (X : characteristic_locus → mem_of_coordinate_extension w.D (N α₀)) (Y : characteristic_locus → mem_of_coordinate_extension w.D h_arg_7831) (h_loc_11452 : K.RelativeDifferentialPointData h_arg_7831)
    (hU : siegel_uniformization_1 (fun o => ((fun α : {α // α ≠ α₀} => iterated_ratio_closure α o), X o, Y o)))
    (u : 𝓞 L) (hu : p.1.ι u ≠ 0) (h_loc_20222 : iterated_ratio_closure α₀ = w.galois_translate 1 X (fun o => u * w.conjugate_integer_family 1 Y o)) :
    siegel_uniformization_1 (fun o α => iterated_ratio_closure α o) ∧
      Indep (residue_coordinates p (iterated_ratio_closure α₀)) (fun o => (X o, fun α : {α // α ≠ α₀} => iterated_ratio_closure α o)) := by
  set W : characteristic_locus → ((α : {α // α ≠ α₀}) → mem_of_coordinate_extension w.D (N α)) := fun o α => iterated_ratio_closure α o
  set b := w.is_transcendence_basis_sum_elim 1
  have hW := (uniform_pair_iff.1 hU).1
  have h_loc_12759 : siegel_uniformization_1 (exi_114 X (exi_114 W Y)) := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hU
      { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  have h_loc_7098 : siegel_uniformization_1 (exi_114 Y (exi_114 X W)) := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hU
      { toFun := fun t => (t.2.2, t.2.1, t.1), invFun := fun t => (t.2.2, t.2.1, t.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  obtain ⟨h_loc_20584, -, h_loc_15161⟩ := uniform_pair_iff.1 h_loc_12759
  obtain ⟨h_mem_1021, -, h_le_3682⟩ := uniform_pair_iff.1 h_loc_7098
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨h_loc_4062, h_loc_11844⟩ := Indep.finite_polynomial_system_estimate h_loc_20584 h_loc_15161
      (fun z => Equiv.addRight (basis_coordinates_mod b (N α₀) (u * exists_uniform_adjoint_residual_bound b z.2)))
    have h_lt_325 : iterated_ratio_closure α₀ = fun ω => (Equiv.addRight (basis_coordinates_mod b (N α₀) (u * exists_uniform_adjoint_residual_bound b (Y ω)))) (X ω) := by
      rw [h_loc_20222]; rfl
    rw [← h_lt_325] at h_loc_4062 h_loc_11844
    have residue_constant_3 : Indep (iterated_ratio_closure α₀) W := Indep.mono h_loc_11844 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)
    have hP : siegel_uniformization_1 (exi_114 (iterated_ratio_closure α₀) W) := uniform_pair_iff.2 ⟨h_loc_4062, hW, residue_constant_3⟩
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hP (Equiv.piSplitAt α₀ (fun α => mem_of_coordinate_extension w.D (N α))).symm
    convert this using 1
    funext o α
    simp only [Equiv.piSplitAt_symm_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  ·
    set 𝔭 : Ideal (𝓞 L) := RingHom.ker p.1.ι
    have h_loc_5735 : (((p.1.P : ℕ) : ℕ) : 𝓞 L) ∈ 𝔭 := prime_mem_ker p.1.ι
    have eva_108 : 𝔭 ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at h_loc_5735
      exact p.1.P.2.ne_zero h_loc_5735
    haveI hprime : 𝔭.IsPrime := RingHom.ker_isPrime _
    haveI hmax : 𝔭.IsMaximal := hprime.isMaximal eva_108
    haveI : Fintype (𝓞 L ⧸ 𝔭) := Fintype.ofFinite _
    let ρ : 𝓞 L →+* 𝓞 L ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
    have exists_det_difference_representation : ∀ {q : ℕ}, ((q : ℕ) : 𝓞 L) ∈ 𝔭 → ((q : ℕ) : 𝓞 L) ∈ RingHom.ker ρ := by
      intro q hq; rw [Ideal.mk_ker]; exact hq
    have h_loc_17895 := exists_det_difference_representation (relative_differential_card_bound K h_loc_11452)
    have h_loc_20264 : ρ u ≠ 0 := by
      intro h
      exact hu ((RingHom.mem_ker).1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    have log_height_add_le_of_finrank_le : ∀ y y' : mem_of_coordinate_extension w.D h_arg_7831, ρ u * ρ (exists_uniform_adjoint_residual_bound b (y + y')) = ρ u * ρ (exists_uniform_adjoint_residual_bound b y) + ρ u * ρ (exists_uniform_adjoint_residual_bound b y') := by
      intro y y'
      rw [← mul_add, ← map_add]
      congr 1
      exact map_eq_of_basis_coordinates_eq b ρ h_loc_17895 (by rw [basis_coordinates_mod_lift_1, basis_coordinates_mod_add, basis_coordinates_mod_lift_1, basis_coordinates_mod_lift_1])
    let f : mem_of_coordinate_extension w.D h_arg_7831 →+ 𝓞 L ⧸ 𝔭 := AddMonoidHom.mk' (fun y => ρ u * ρ (exists_uniform_adjoint_residual_bound b y)) log_height_add_le_of_finrank_le
    have hf : Function.Surjective f := by
      intro r
      obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.1 (mul_right_injective₀ h_loc_20264)) r
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      refine ⟨basis_coordinates_mod b h_arg_7831 t, ?_⟩
      show ρ u * ρ (exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b h_arg_7831 t)) = r
      rw [← hs]
      show ρ u * ρ (exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b h_arg_7831 t)) = ρ u * ρ t
      rw [map_eq_of_basis_coordinates_eq b ρ h_loc_17895 (basis_coordinates_mod_lift_1 b (basis_coordinates_mod b h_arg_7831 t))]
    have h_loc_22855 : siegel_uniformization_1 (fun o => f (Y o)) := siegel_uniformization_1.comp h_mem_1021 (prime_condition_of_surjective f hf)
    have h_loc_24041 : Indep (fun o => f (Y o)) (exi_114 X W) :=
      Indep.mono h_le_3682 (fun ω ω' h => by simp only [h]) (FiniteMeasureModels.random_variable_relation_refl _)
    obtain ⟨-, h_loc_5685⟩ := Indep.finite_polynomial_system_estimate h_loc_22855 h_loc_24041 (fun z => Equiv.addLeft (ρ (exists_uniform_adjoint_residual_bound b z.1)))
    let ῑ : 𝓞 L ⧸ 𝔭 →+* prime_field_alg_closure p.1.P := Ideal.Quotient.lift 𝔭 p.1.ι (fun a ha => (RingHom.mem_ker).1 ha)
    have lie_103 := relative_differential_card_bound K (h_le_8100 α₀)
    have nonvanishing_on_closed_ball_of_frequently : ∀ ω, residue_coordinates p (iterated_ratio_closure α₀) ω = ῑ ((Equiv.addLeft (ρ (exists_uniform_adjoint_residual_bound b (X ω)))) (f (Y ω))) := by
      intro ω
      have h1 : residue_coordinates p (iterated_ratio_closure α₀) ω = p.1.ι (exists_uniform_adjoint_residual_bound b (X ω + basis_coordinates_mod b (N α₀) (u * exists_uniform_adjoint_residual_bound b (Y ω)))) := by
        simp only [residue_coordinates, h_loc_20222]; rfl
      rw [h1, map_eq_of_basis_coordinates_eq b p.1.ι lie_103 (s := exists_uniform_adjoint_residual_bound b (X ω + basis_coordinates_mod b (N α₀) (u * exists_uniform_adjoint_residual_bound b (Y ω))))
        (t := exists_uniform_adjoint_residual_bound b (X ω) + u * exists_uniform_adjoint_residual_bound b (Y ω)) (by rw [basis_coordinates_mod_lift_1, basis_coordinates_mod_add, basis_coordinates_mod_lift_1])]
      show _ = ῑ (ρ (exists_uniform_adjoint_residual_bound b (X ω)) + ρ u * ρ (exists_uniform_adjoint_residual_bound b (Y ω)))
      simp only [ῑ, ρ, map_add, map_mul, Ideal.Quotient.lift_mk]
    exact Indep.mono h_loc_5685 (fun ω ω' h => by rw [nonvanishing_on_closed_ball_of_frequently ω, nonvanishing_on_closed_ball_of_frequently ω', h]) (FiniteMeasureModels.random_variable_relation_refl _)

end com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure
