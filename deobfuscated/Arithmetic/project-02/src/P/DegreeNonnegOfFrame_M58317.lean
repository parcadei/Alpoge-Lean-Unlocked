import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace LocalDivisorSpaces

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem degree_nonneg_of_frame (k : NormalLevelSubgroup) (transcendence_basis_specialization_step : DiscriminantErrorHypotheses) {t : Ω} (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t)
    {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {P : Finset S.monodromy_comparison_condition} (hP : IntegralModelGeneration X b.1 M P) (i : S.ι) : 0 ≤ S.d i := by
  have hpre := hP.model.pre
  obtain ⟨⟨hne_106, hK0, hds⟩, -⟩ := transcendence_basis_specialization_step.discriminant_error_control L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := transcendence_basis_specialization_step.mul L Ω F t hB X b S M hpre
  obtain ⟨lift_compatibility_1, h_arg_589, h_le_6051⟩ := (hmul _ hne_106).1 3
  obtain ⟨-, bounded_field_representation_one, eva_108, h_loc_2874, -⟩ := transcendence_basis_specialization_step.one L Ω F t hB X b S M hpre _ lift_compatibility_1
  obtain ⟨-, -, exists_weighted_homogeneous_monic_relation⟩ := transcendence_basis_specialization_step.deg L Ω F t hB X b S M hpre _ lift_compatibility_1
  obtain ⟨P₀⟩ := (@k.has_100.algebraic_field_condition_1 L (S.K i) _ _ _ _).nonempty
  set β : S.monodromy_comparison_condition := ⟨i, P₀⟩ with hβ
  obtain ⟨s, hs, uniform_point_valuation_bound, exi_115⟩ := hP.gen β
  have h_le_2991 := (k.form.frame_valuation L Ω F t hB X b S M hpre 3 (by norm_num) s hs).2
  have h_loc_1336 : height_ratio_le M ((M.gen X)⁻¹ ^ (3 : ℤ)) = (3 : ℤ) • X.K := by
    rw [h_arg_589, hK0]
  have hmem : s ∈ valuation_admissible_set M ((M.gen X)⁻¹ ^ (3 : ℤ)) := by
    refine (h_loc_2874 s).2 ⟨?_, ?_⟩
    · rw [h_loc_1336]
      simpa [Frame.R] using hs
    · refine Finset.sup_le fun j _ => ?_
      have hj : M.complex_differentiable_iff_antilinear_zero X 3 j s ≤ 1 := by
        rw [h_le_2991] at uniform_point_valuation_bound
        exact (Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X 3 i s) (Finset.mem_univ j)).trans uniform_point_valuation_bound
      rw [(h_le_6051 j).2.2, (hds j).2]
      simpa [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, map_div₀, map_zpow₀] using hj
  have ha : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β ∈ M.Pol_101 β := hmem β
  have heq : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β = s * M.gen X β ^ 3 := by
    simp [div_eq_mul_inv]
  have hR := ((transcendence_basis_specialization_step.rings L Ω F t hB X b S M hpre).2 β).2.2.2 _ ha
  have h_loc_15145 : M.ev β (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
    rw [heq]
    exact exi_115
  obtain ⟨ha0, h_le_4089⟩ := hR.2.2.2.mp h_loc_15145
  have hv1 : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) = 1 := by
    have h1 := ha.2.1
    have h2 := h_le_4089.2.1
    rw [map_inv₀] at h2
    have hpos : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
      simpa using ha0
    exact le_antisymm h1 (by rwa [inv_le_one₀ (pos_iff_ne_zero.mpr hpos)] at h2)
  have h_loc_22412 : ((M.gen X)⁻¹ ^ (3 : ℤ)) β ≠ 0 := lift_compatibility_1.ne β
  have hvs : M.v β.1 s = coordinate_value_sup M ((M.gen X)⁻¹ ^ (3 : ℤ)) β.1 := by
    rw [(bounded_field_representation_one β).2.2.1]
    rw [map_div₀] at hv1
    exact (div_eq_one_iff_eq ((M.v β.1).ne_zero_iff.mpr h_loc_22412)).mp hv1
  have h0 := exists_weighted_homogeneous_monic_relation s hmem β.1 hvs
  rw [(h_le_6051 β.1).2.1, (hds β.1).1] at h0
  simpa [hβ] using h0

end LocalDivisorSpaces

theorem valuative_reduction_condition_holds : valuative_reduction_condition := by
  intro k transcendence_basis_specialization_step L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP
  have hpre := hM.pre
  have hd : ∀ i, 0 ≤ S.d i := LocalDivisorSpaces.degree_nonneg_of_frame k transcendence_basis_specialization_step hB X b hP
  have hsum := k.model.degree L Ω F t hB X b S M hpre
  obtain ⟨⟨hne_106, hK0, hds⟩, -⟩ := transcendence_basis_specialization_step.discriminant_error_control L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := transcendence_basis_specialization_step.mul L Ω F t hB X b S M hpre
  have ten_101 : ∀ n : ℕ, CompatibleLocalFactors M ((M.gen X)⁻¹ ^ (n : ℤ)) ∧ height_ratio_le M ((M.gen X)⁻¹ ^ (n : ℤ)) = n • X.K ∧
      ∀ i, valuation_exponent M ((M.gen X)⁻¹ ^ (n : ℤ)) i = n * S.d i := by
    intro n
    obtain ⟨h1, h2, h3⟩ := (hmul _ hne_106).1 n
    exact ⟨h1, by rw [h2, hK0, natCast_zsmul], fun i => by rw [(h3 i).2.1, (hds i).1]⟩
  refine ⟨hd, ?_, ?_⟩
  · have eva_108 : (fun i => S.d i) ≠ 0 := by
      intro h
      have h0 : ∑ i, S.d i = 0 := Finset.sum_eq_zero fun i _ => by simpa using congrFun h i
      omega
    obtain ⟨n₀, local_section_compatible, h_loc_10308, h_loc_17015, hle⟩ := (transcendence_basis_specialization_step.complex_transform_1 L Ω F t hB X b S M hpre).2 (fun i => S.d i)
      (∑ j, (S.d j + S.val j) + 3) (Pi.le_def.mpr fun i => hd i) eva_108
    refine ⟨n₀, fun n hn => ⟨(M.gen X)⁻¹ ^ (n : ℤ) * local_section_compatible, ?_⟩⟩
    obtain ⟨h_le_7775, h_ne_zero_472, hdn⟩ := ten_101 n
    obtain ⟨hG, hK, wed_100⟩ := (hmul _ h_le_7775).2.1 local_section_compatible h_loc_10308
    refine ⟨hG, by rw [hK, h_ne_zero_472, h_loc_17015, add_zero], fun i => ?_⟩
    rw [(wed_100 i).2.1, hdn i]
    have h1 := hle n hn i
    have h2 : S.d i + S.val i ≤ ∑ j, (S.d j + S.val j) :=
      Finset.single_le_sum (f := fun j => S.d j + (S.val j : ℤ))
        (fun j _ => add_nonneg (hd j) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    omega
  · intro h_loc_15324 n hn3
    have com_102 : ∀ i, S.val i = 0 := fun i => by simp [FiniteFieldFamily.val, h_loc_15324]
    have h_loc_8599 : ∀ β : S.monodromy_comparison_condition, S.adj_100 β = β := fun β => by
      by_contra h
      have hmem : β ∈ S.filtration_data_of_injective_cast := by simpa [FiniteFieldFamily.filtration_data_of_injective_cast] using h
      simp [h_loc_15324] at hmem
    have hconn := k.conn L Ω F t hB hg X b S M hM
    have bounded_field_representation_one : ∀ i j : S.ι, i = j := fun i j => by
      have hu := hconn {i} (Set.singleton_nonempty i) (fun β hβ => by rw [h_loc_8599]; exact hβ)
      have hj : j ∈ ({i} : Set S.ι) := hu ▸ Set.mem_univ j
      exact (Set.mem_singleton_iff.mp hj).symm
    refine ⟨(M.gen X)⁻¹ ^ (n : ℤ), (ten_101 n).1, (ten_101 n).2.1, fun i => ?_⟩
    rw [(ten_101 n).2.2 i, com_102 i]
    have hdi : ∑ j, S.d j = S.d i :=
      Finset.sum_eq_single i (fun j _ hj => absurd (bounded_field_representation_one j i) hj) (by simp)
    have h2 : 2 ≤ S.d i := by omega
    have h3 : (3 : ℤ) ≤ n := by exact_mod_cast hn3
    push_cast
    nlinarith

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
