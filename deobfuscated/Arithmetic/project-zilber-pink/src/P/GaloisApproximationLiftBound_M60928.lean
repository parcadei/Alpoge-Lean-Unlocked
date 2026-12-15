module
public import P.ResidueFamilyCompatibility_M83297
public import P.BasisCoordinatesModAdd_M84343
public import P.UniformCoordinateOfUniform_M44495
public import P.ModularBasisShiftRelation_M19287
public import P.GaloisResidueApproximation_M48336
public import P.CoordinateExtensionJointRelation_M00539
public import P.GaloisBasisCoordinateBound_M64612

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ResidueSet

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals}
  {p : PadicComplexValuation L} {s : σ → ℝ} {cS : ℕ}

theorem galois_approximation_lift_bound (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L}
    (h_loc_16457 : NumberField.house (π : L) ≤ sc.T) (hW : w.extension_set_of_finset ^ 10 ≤ sc.T) {h_loc_1304 : σ → Type} [∀ α, Fintype (h_loc_1304 α)]
    (X : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)) (Rx : characteristic_locus → ∀ α, h_loc_1304 α) (U : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.exponents α))
    (V₀ : characteristic_locus → ∀ _ : σ, mem_of_coordinate_extension w.D (ST.h ^ 2)) (H : characteristic_locus → ∀ _ : σ, mem_of_coordinate_extension w.D ST.h)
    (Lt : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α)) (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α))
    (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H Lt))) Y₀))) :
    let upper_half_plane_quadruple := combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := combine_residue_coordinates_of_basis (w.is_transcendence_basis_sum_elim scaled_pair_sum) q ST.exponents (fun _ => ST.h) ST.D (fun _ => π) X U upper_half_plane_quadruple
    let U₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.exponents α) := fun ω α =>
      U ω α - basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (ST.exponents α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple ω α))
    siegel_uniformization_1 (fun ω α => (Z ω α, U₀ ω α, upper_half_plane_quadruple ω α)) ∧ siegel_uniformization_1 U₀ ∧
      (∀ α, observable_relation (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, upper_half_plane_quadruple ω α))) ∧
      (∀ α, siegel_uniformization_1 (exi_114 (fun ω => X ω α) (fun ω => upper_half_plane_quadruple ω α))) ∧
      ∀ α, thi_100 (fun ω => w.conjugate_integer_family scaled_pair_sum (fun ω => X ω α) ω ≠
        w.conjugate_integer_family scaled_pair_sum (fun ω => Z ω α) ω + w.conjugate_integer_family scaled_pair_sum (fun ω => U₀ ω α) ω) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  intro upper_half_plane_quadruple Z U₀
  have hT : siegel_uniformization_1 (fun ω α => (Z ω α, U₀ ω α, upper_half_plane_quadruple ω α)) :=
    FiniteResidueOperators.galois_approximation_residue_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) π X Rx U V₀ H Lt Y₀ wed_100
  have hXY : siegel_uniformization_1 (fun ω α => (X ω α, upper_half_plane_quadruple ω α)) := FiniteResidueOperators.galois_residue_approximation X Rx U V₀ H Lt Y₀ wed_100
  have h_mem_114 : siegel_uniformization_1 U := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right wed_100))
  have k : ∀ ω α, X ω α = Z ω α + basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (U ω α)) -
      basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple ω α)) := by
    intro ω α
    simp only [Z, combine_residue_coordinates_of_basis]
    ring
  refine ⟨hT, ?_, ?_, fun α => (joint_iff_marginals_and_independence.1 hXY).1 α, ?_⟩
  · let e : (∀ α, mem_of_coordinate_extension w.D (q α) × mem_of_coordinate_extension w.D (ST.exponents α) × mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, mem_of_coordinate_extension w.D (ST.exponents α)) × (∀ α, mem_of_coordinate_extension w.D (q α) × mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, log_104, split_variable_equiv⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (ST.exponents α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple ω α)) :=
        (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (ST.exponents α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple ω' α)) :=
        (sub_add_cancel _ _).symm
      rw [h1, h2, log_104, split_variable_equiv]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, split_variable_equiv]
  · intro α
    obtain ⟨B, hB, hnum⟩ := NumberFieldGalois_7.galois_basis_coordinate_bound ST h_loc_16457 hW α
    have h_loc_10422 : siegel_uniformization_1 (fun ω => Z ω α) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 ((joint_iff_marginals_and_independence.1 hT).1 α)
    have h_loc_1831 : siegel_uniformization_1 (fun ω => U ω α) := (joint_iff_marginals_and_independence.1 h_mem_114).1 α
    exact le_trans (ResidueLevelMaps.uniformization_basis_translation (w.is_transcendence_basis_sum_elim scaled_pair_sum) (Z := fun ω => Z ω α) (X := fun ω => X ω α)
      (U := fun ω => U ω α) (t := fun ω => π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple ω α)) h_loc_10422 h_loc_1831 (fun ω => k ω α)
      (fun ω => hB (upper_half_plane_quadruple ω α))) hnum

theorem galois_approximation_coordinate_bound (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) {h_loc_1304 : σ → Type} [∀ α, Fintype (h_loc_1304 α)]
    (X : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)) (Rx : characteristic_locus → ∀ α, h_loc_1304 α) (U : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.exponents α))
    (V₀ : characteristic_locus → ∀ _ : σ, mem_of_coordinate_extension w.D (ST.h ^ 2)) (H : characteristic_locus → ∀ _ : σ, mem_of_coordinate_extension w.D ST.h)
    (Lt : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α)) (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α))
    (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H Lt))) Y₀))) :
    siegel_uniformization_1 (lift_galois_coordinates ST V₀ H Lt) ∧ ∀ α, thi_100 (fun ω => combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D
      (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀) (combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H Lt Y₀) ω α ≠ lift_galois_coordinates ST V₀ H Lt ω α) ≤
        2 * (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hG : siegel_uniformization_1 (exi_114 U (exi_114 V₀ (exi_114 H Lt))) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right wed_100)
  refine ⟨FiniteResidueOperators.iterated_trace_bound (n := ST.D) hG, fun α => ?_⟩
  have h_loc_3049 : siegel_uniformization_1 H := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right (FiniteMeasureModels.uniformization_right hG))
  have hH : siegel_uniformization_1 (fun ω => H ω α) := (joint_iff_marginals_and_independence.1 h_loc_3049).1 α
  have hb := ResidueLevelMaps.frame_coordinate_probability_bound (n := ST.D α) (V₀ := fun ω => V₀ ω α) (Lt := fun ω => Lt ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  exact le_trans hb (div_le_div_of_nonneg_right (by linarith) hh.le)

theorem galois_approximation_family_bound (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) {π : 𝓞 L} {h_loc_1304 : σ → Type}
    [∀ α, Fintype (h_loc_1304 α)] (X : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)) (Rx : characteristic_locus → ∀ α, h_loc_1304 α)
    (U : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.exponents α)) (V₀ : characteristic_locus → ∀ _ : σ, mem_of_coordinate_extension w.D (ST.h ^ 2))
    (H : characteristic_locus → ∀ _ : σ, mem_of_coordinate_extension w.D ST.h) (Lt : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α)) (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α))
    (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H Lt))) Y₀))) (h_loc_191 : residue_coordinate_space)
    (h_loc_12784 : prime_power_lift_condition_reindex h_loc_191 (combine_residue_coordinates_of_basis (w.is_transcendence_basis_sum_elim scaled_pair_sum) q ST.exponents (fun _ => ST.h) ST.D (fun _ => π) X U
        (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀)) =
      combine_residue_coordinates_of_basis (w.is_transcendence_basis_sum_elim scaled_pair_sum) q ST.exponents (fun _ => ST.h) ST.D (fun _ => π) X U (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀))
    (h_loc_9466 : prime_power_lift_condition_reindex h_loc_191 U = U)
    (h_loc_12284 : prime_power_lift_condition_reindex h_loc_191 (combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H Lt Y₀) = combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H Lt Y₀)
    (h_loc_23827 : prime_power_lift_condition_reindex h_loc_191 (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀) =
      combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀) (combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H Lt Y₀)) :
    siegel_uniformization_1 (fun ω α => (X ω α, combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H Lt Y₀ ω α)) ∧
      ∀ α, thi_100 (fun ω => prime_power_lift_condition_reindex h_loc_191 X ω α ≠ w.galois_translate scaled_pair_sum (fun ω => X ω α)
        (fun ω => -(π * w.conjugate_integer_family scaled_pair_sum (fun ω => combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H Lt Y₀ ω α) ω)) ω) ≤
          (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine ⟨FiniteResidueOperators.coordinate_extension_joint_relation X Rx U V₀ H Lt Y₀ wed_100, fun α => ?_⟩
  have h_loc_18776 : siegel_uniformization_1 (fun ω => combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    FiniteMeasureModels.uniformization_right ((joint_iff_marginals_and_independence.1 (FiniteResidueOperators.galois_residue_approximation X Rx U V₀ H Lt Y₀ wed_100)).1 α)
  set upper_half_plane_quadruple := combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀ with h_loc_2056
  set W := combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H Lt Y₀ with hW
  set Z := combine_residue_coordinates_of_basis (w.is_transcendence_basis_sum_elim scaled_pair_sum) q ST.exponents (fun _ => ST.h) ST.D (fun _ => π) X U upper_half_plane_quadruple with int_109
  have k : ∀ ω, X ω α = Z ω α + basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (U ω α)) -
      basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple ω α)) := by
    intro ω
    rw [int_109]
    simp only [combine_residue_coordinates_of_basis]
    ring
  have hX' : ∀ ω, prime_power_lift_condition_reindex h_loc_191 X ω α = X ω α + basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple ω α)) -
      basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (q α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum)
        (fun j => upper_half_plane_quadruple ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)))) := by
    intro ω
    have eZ : Z (h_loc_191.1.symm ω) α = Z ω α := congrFun (congrFun h_loc_12784 ω) α
    have log_104 : U (h_loc_191.1.symm ω) α = U ω α := congrFun (congrFun h_loc_9466 ω) α
    have split_variable_equiv : upper_half_plane_quadruple (h_loc_191.1.symm ω) α = fun j => upper_half_plane_quadruple ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun h_loc_23827 ω) α
    show X (h_loc_191.1.symm ω) α = _
    rw [k (h_loc_191.1.symm ω), eZ, log_104, split_variable_equiv, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := ResidueLevelMaps.modular_basis_shift_relation (w.is_transcendence_basis_sum_elim scaled_pair_sum) π (X := fun ω => X ω α) (X' := fun ω => prime_power_lift_condition_reindex h_loc_191 X ω α)
    (Y := fun ω => upper_half_plane_quadruple ω α) (W := fun ω => W ω α) h_loc_18776 hX' hM
  have e : (Fintype.card w.D : ℝ) * (1 / ST.h) = Fintype.card w.D / ST.h := by ring
  exact le_trans hb e.le

end com_125.Field.Quantitative_1
