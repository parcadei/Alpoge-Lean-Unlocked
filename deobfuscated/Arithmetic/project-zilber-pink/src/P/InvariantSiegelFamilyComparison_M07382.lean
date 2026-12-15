module
public import P.ExtendCoordinateFamily_M91243
public import P.ExistsUniformDifferentialPointBound_M52908
public import P.UniformizationRowSum_M31066
public import P.DifferentialCoverTransform_M59972
public import P.ExistsLipschitzRemainder_M12605
public import P.PrimePowerLiftConditionReindex_M74183
public import P.DisjointAverageNormDistBounds_M28661
public import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.AdelicIntegration_4
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_uniform_pair_shift (w : FlatUltrafilterModel L) {ν : Type} [Fintype ν] [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (hX : siegel_uniformization_1 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : ℤ) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g (X x) = w.galois_translate 1 (X x) (fun o => (u : 𝓞 L) * w.conjugate_integer_family 1 (X y) o) ∧
      prime_power_lift_condition_reindex g⁻¹ (X x) = w.galois_translate 1 (X x) (fun o => (-u : 𝓞 L) * w.conjugate_integer_family 1 (X y) o) ∧
      ∀ γ, γ ≠ x → prime_power_lift_condition_reindex g (X γ) = X γ ∧ prime_power_lift_condition_reindex g⁻¹ (X γ) = X γ := by
  let Z : characteristic_locus → (∀ γ : {γ // γ ≠ x}, mem_of_coordinate_extension w.D (Alg_100 γ)) := fun o γ => X γ o
  have hsplit : siegel_uniformization_1 (exi_114 (X x) Z) := siegel_uniformization_comp_equiv hX (Equiv.piSplitAt x fun γ => mem_of_coordinate_extension w.D (Alg_100 γ))
  obtain ⟨h_loc_12542, -, hind⟩ := uniform_pair_iff.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, mem_of_coordinate_extension w.D (Alg_100 γ)) → mem_of_coordinate_extension w.D (Alg_100 x) ≃ mem_of_coordinate_extension w.D (Alg_100 x) := fun z =>
    Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (Alg_100 x) ((u : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := exists_reindex_of_indep h_loc_12542 hind e
  have hinv : ∀ o, (g⁻¹ : residue_coordinate_space).1.symm o = g.1 o := fun o => rfl
  refine ⟨g, by rw [hg1]; rfl, ?_, fun γ hγ => ⟨?_, ?_⟩⟩
  · funext o
    have h1 : X x o = X x (g.1 o) + basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (Alg_100 x) ((u : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X y (g.1 o))) := by
      have := congrFun hg1 (g.1 o)
      simpa [prime_power_lift_condition_reindex, Function.comp, e, Z] using this
    have h2 : X y o = X y (g.1 o) := by
      have := congrFun (congrFun hg2 (g.1 o)) ⟨y, hxy.symm⟩
      simpa [prime_power_lift_condition_reindex, Function.comp, Z] using this
    show X x ((g⁻¹ : residue_coordinate_space).1.symm o) = X x o + basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (Alg_100 x) ((-u : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X y o))
    rw [hinv, h1, h2, neg_mul, ← coordinates_eq_basis_mod, ← coordinates_eq_basis_mod, map_neg, add_neg_cancel_right]
  · funext o
    exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩
  · funext o
    have := congrFun (congrFun hg2 (g.1 o)) ⟨γ, hγ⟩
    show X γ ((g⁻¹ : residue_coordinate_space).1.symm o) = X γ o
    rw [hinv]
    simpa [prime_power_lift_condition_reindex, Function.comp, Z] using this.symm

theorem invariant_siegel_family_comparison_2 {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {ν : Type} [Fintype ν] [DecidableEq ν] {Alg_100 : ν → ℕ}
    [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind)
    (X X' : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (hX : ∀ γ, siegel_uniformization_1 (X γ)) (g : residue_coordinate_space) (hg : ∀ γ, prime_power_lift_condition_reindex g (X γ) = X' γ) :
    g • Λ.field_range_le_of_ratios_generate X = Λ.field_range_le_of_ratios_generate X' := by
  show g • prime_power_fiber_scaling_finset_sum Finset.univ (fun γ => Λ.part γ (X γ)) = prime_power_fiber_scaling_finset_sum Finset.univ (fun γ => Λ.part γ (X' γ))
  rw [smul_finset_sum_character_1]
  congr 1
  funext γ
  rw [Λ.eqv γ g (X γ) (hX γ), hg γ]

theorem residue_smul_uniform_family (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {κ : Type} [Fintype κ] {h_arg_7776 : κ → ℕ} [∀ α, NeZero (h_arg_7776 α)]
    (sequence_index_bound : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (h_arg_7776 α)) (hXs : ∀ α, siegel_uniformization_1 (sequence_index_bound α)) (t : κ → ℝ≥0) (g : residue_coordinate_space) :
    g • exists_iterate_close_to_constant w.W (fun α => residue_coordinates p (sequence_index_bound α)) t = exists_iterate_close_to_constant w.W (fun α => residue_coordinates p (prime_power_lift_condition_reindex g (sequence_index_bound α))) t := by
  unfold exists_iterate_close_to_constant
  rw [smul_finset_sum_character_1]
  congr 1
  funext α
  have hloc : Loc (residue_coordinates p (sequence_index_bound α)) := by
    obtain ⟨I, hI⟩ := (hXs α).1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z)) (hI h)⟩
  rw [smul_comm, smul_local_observable g hloc]
  rfl

theorem conjugate_integer_matrix_product (w : FlatUltrafilterModel L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {Y : characteristic_locus → mem_of_coordinate_extension w.D q'} (hXY : siegel_uniformization_1 (exi_114 X Y)) (u : ℤ) :
    thi_100 (fun o => w.conjugate_integer_family 1 (w.galois_translate 1 X (fun o => (u : 𝓞 L) * w.conjugate_integer_family 1 Y o)) o ≠ w.conjugate_integer_family 1 X o + (u : 𝓞 L) * w.conjugate_integer_family 1 Y o) ≤
      (Fintype.card w.D : ℝ) * u.natAbs * q' / q := by
  have hX : siegel_uniformization_1 X := (uniform_pair_iff.1 hXY).1
  have ht : Indep X (fun o => (u : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (Y o)) :=
    (uniform_pair_iff.1 hXY).2.2.mono (random_variable_relation_refl X) (fun a b h => by simp only [h])
  have hB : ∀ o, basis_coordinate_size (w.is_transcendence_basis_sum_elim 1) ((u : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (Y o)) ≤ u.natAbs * q' := by
    intro o
    refine Finset.sup_le fun j _ => ?_
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, repr_lift_apply, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ((Int.natAbs_natCast _).trans_le (ZMod.val_lt (Y o j)).le)
  refine (modular_shift_error_bound (w.is_transcendence_basis_sum_elim 1) hX ht hB).trans (le_of_eq ?_)
  push_cast
  ring

theorem ncard_range_le_place_index_pow (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) (f : characteristic_locus → prime_field_alg_closure p.1.P) (hf : ∀ o, f o ∈ Set.range p.1.ι) :
    (Set.range f).ncard ≤ place_index p ^ Fintype.card w.D := by
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.2.ne_zero⟩
  let F : (w.D → ZMod (p.1.P : ℕ)) → prime_field_alg_closure p.1.P :=
    fun v => ∑ j, ZMod.castHom (dvd_refl _) (prime_field_alg_closure p.1.P) (v j) * p.1.ι (w.ω j)
  have hsub : Set.range f ⊆ Set.range F := by
    rintro _ ⟨o, rfl⟩
    obtain ⟨a, ha⟩ := hf o
    refine ⟨fun j => ((w.ω.repr a j : ℤ) : ZMod (p.1.P : ℕ)), ?_⟩
    rw [← ha]
    conv_rhs => rw [← w.ω.sum_repr a]
    simp [F, map_sum, zsmul_eq_mul]
  calc (Set.range f).ncard ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ (Set.univ : Set (w.D → ZMod (p.1.P : ℕ))).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = place_index p ^ Fintype.card w.D := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicIntegration_4
