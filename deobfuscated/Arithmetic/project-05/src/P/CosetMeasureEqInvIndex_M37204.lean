module
public import P.Core_M98568

@[expose] public section
noncomputable section
namespace Ari_102.Pri_101.ResidueIdeals
open PrimeLocalAnalysis
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
  {T : characteristic_locus → A}

theorem coset_measure_eq_inv_index (hT : siegel_uniformization_1 T) (K : AddSubgroup A) (x : A) : thi_100 (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have : Fintype (A ⧸ K) := Fintype.ofFinite _
  have eventually_norm_sub_fderiv_le_second_variable := hT.comp (prime_condition_of_surjective (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K))
  rw [AddSubgroup.index, Nat.card_eq_fintype_card, ← eventually_norm_sub_fderiv_le_second_variable.2 (QuotientAddGroup.mk' K x)]
  exact FiniteMeasureModels.frame_matrix_congr fun ω => QuotientAddGroup.eq_iff_sub_mem.symm

omit [Fintype A] in
theorem index_inf_mul_index_sup (K K' : AddSubgroup A) : (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_right : K ⊓ K' ≤ K'),
    ← AddSubgroup.relIndex_mul_index (le_sup_left : K ≤ K ⊔ K'), AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_sup_left, mul_right_comm]

theorem measure_condition_comp (hT : siegel_uniformization_1 T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ) (exists_det_difference_representation : e.ker = f.ker ⊔ f'.ker) :
    characteristic_locus_compatibility_1 (f ∘ T) (f' ∘ T) (e ∘ T) := by
  refine ⟨hT.1.comp f, hT.1.comp f', hT.1.comp e, fun c z t => ?_⟩
  have gradient_eq_fderiv_sum : ∀ {x y}, f x = f y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (exists_det_difference_representation ▸ AddSubgroup.mem_sup_left (f.sub_mem_ker_iff.2 h))
  have h_loc_5184 : ∀ {x y}, f' x = f' y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (exists_det_difference_representation ▸ AddSubgroup.mem_sup_right (f'.sub_mem_ker_iff.2 h))
  simp only [Function.comp_apply]
  by_cases hx : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := hx
    have h₁ : thi_100 (fun ω => f (T ω) = f x ∧ f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / (f.ker ⊓ f'.ker).index := by
      rw [← coset_measure_eq_inv_index hT _ x]
      refine FiniteMeasureModels.frame_matrix_congr fun ω => ?_
      rw [AddSubgroup.mem_inf, f.sub_mem_ker_iff, f'.sub_mem_ker_iff]
      exact and_congr_right fun h => and_iff_left (gradient_eq_fderiv_sum h)
    have h₂ : thi_100 (fun ω => e (T ω) = e x) = 1 / (f.ker ⊔ f'.ker).index := by
      rw [← coset_measure_eq_inv_index hT _ x, ← exists_det_difference_representation]
      exact FiniteMeasureModels.frame_matrix_congr fun ω => e.sub_mem_ker_iff.symm
    have h₃ : thi_100 (fun ω => f (T ω) = f x ∧ e (T ω) = e x) = 1 / f.ker.index := by
      rw [← coset_measure_eq_inv_index hT _ x]
      exact FiniteMeasureModels.frame_matrix_congr fun ω => (and_iff_left_of_imp gradient_eq_fderiv_sum).trans f.sub_mem_ker_iff.symm
    have h₄ : thi_100 (fun ω => f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / f'.ker.index := by
      rw [← coset_measure_eq_inv_index hT _ x]
      exact FiniteMeasureModels.frame_matrix_congr fun ω => (and_iff_left_of_imp h_loc_5184).trans f'.sub_mem_ker_iff.symm
    rw [h₁, h₂, h₃, h₄, one_div_mul_one_div, one_div_mul_one_div, ← Nat.cast_mul, ← Nat.cast_mul,
      index_inf_mul_index_sup]
  ·
    rw [FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω h => hx ⟨T ω, h⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! both
    obtain ⟨ω, hc, ht⟩ := not_forall_not.1 fun h => both.1 (FiniteMeasureModels.measure_eq_zero_of_forall_not h)
    obtain ⟨ω', hz, ht'⟩ := not_forall_not.1 fun h => both.2 (FiniteMeasureModels.measure_eq_zero_of_forall_not h)
    obtain ⟨k, hk, k', hk', sum⟩ := AddSubgroup.mem_sup.1 (exists_det_difference_representation ▸ e.sub_mem_ker_iff.2 (ht.trans ht'.symm))
    have hf : f (T ω - k) = f (T ω) := by rw [map_sub, hk, sub_zero]
    have hf' : f' (T ω - k) = f' (T ω') := by
      rw [sub_eq_iff_eq_add.1 sum.symm, add_assoc, add_sub_cancel_left, map_add, hk', zero_add]
    exact hx ⟨T ω - k, hf.trans hc, hf'.trans hz, (gradient_eq_fderiv_sum hf).trans ht⟩

end Ari_102.Pri_101.ResidueIdeals
