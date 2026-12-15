import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_relation_of_mem_ker

variable {L : Type} [Field L] (S : FiniteFieldFamily L) (w : S.monodromy_comparison_condition → ℚ)

theorem adjoint_mem_marked_fiber {β : S.monodromy_comparison_condition} (h : β ∈ S.filtration_data_of_injective_cast) : S.adj_100 β ∈ S.filtration_data_of_injective_cast := by
  simp only [FiniteFieldFamily.filtration_data_of_injective_cast, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.pointwise_refl_eq_1]
  exact fun e => h e.symm

def etale_solution_det : (S.ι → ℚ) →ₗ[ℚ] (S.ι → ℚ) where
  toFun h i := ∑ β ∈ S.filtration_data_of_injective_cast with β.1 = i, w β * (h β.1 - h (S.adj_100 β).1)
  map_add' h g := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by ring
  map_smul' c h := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

def norm_sum_le_homogeneous_card : (S.ι → ℚ) →ₗ[ℚ] ℚ where
  toFun e := ∑ i, e i
  map_add' e f := by simp [Finset.sum_add_distrib]
  map_smul' c e := by simp [Finset.mul_sum]

theorem etale_solution_eq_weighted_sum (h : S.ι → ℚ) (i : S.ι) :
    etale_solution_det S w h i = ∑ β ∈ S.filtration_data_of_injective_cast with β.1 = i, w β * (h β.1 - h (S.adj_100 β).1) := rfl

theorem weighted_sum_le_of_margin (hw : ∀ β ∈ S.filtration_data_of_injective_cast, 0 < w β ∧ w (S.adj_100 β) = w β) :
    LinearMap.range (etale_solution_det S w) ≤ LinearMap.ker (norm_sum_le_homogeneous_card S) := by
  rintro _ ⟨h, rfl⟩
  show ∑ i, etale_solution_det S w h i = 0
  simp only [etale_solution_eq_weighted_sum]
  rw [Finset.sum_fiberwise S.filtration_data_of_injective_cast (fun β => β.1) (fun β => w β * (h β.1 - h (S.adj_100 β).1))]
  have hs : ∑ β ∈ S.filtration_data_of_injective_cast, w β * h (S.adj_100 β).1 = ∑ β ∈ S.filtration_data_of_injective_cast, w β * h β.1 :=
    Finset.sum_nbij' S.adj_100 S.adj_100 (fun β hβ => adjoint_mem_marked_fiber S hβ) (fun β hβ => adjoint_mem_marked_fiber S hβ)
      (fun β _ => S.pointwise_refl_eq_1 β) (fun β _ => S.pointwise_refl_eq_1 β)
      (fun β hβ => by rw [(hw β hβ).2])
  simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]

theorem constant_of_etale_det_eq_zero (hc : S.LocalSiegelChart) (hw : ∀ β ∈ S.filtration_data_of_injective_cast, 0 < w β ∧ w (S.adj_100 β) = w β)
    {h : S.ι → ℚ} (hh : etale_solution_det S w h = 0) (i j : S.ι) : h i = h j := by
  have := S.pos
  obtain ⟨m, hm⟩ := Finite.exists_max h
  have key : {i | h i = h m} = Set.univ := by
    refine hc _ ⟨m, rfl⟩ fun β hβ => ?_
    simp only [Set.mem_ofPred_eq] at hβ ⊢
    by_cases hn : β ∈ S.filtration_data_of_injective_cast
    · have h0 := congrFun hh β.1
      rw [etale_solution_eq_weighted_sum, Pi.zero_apply] at h0
      have hnn : ∀ b ∈ S.filtration_data_of_injective_cast.filter (fun b => b.1 = β.1),
          0 ≤ w b * (h b.1 - h (S.adj_100 b).1) := by
        intro b hb
        rw [Finset.mem_filter] at hb
        refine mul_nonneg (hw b hb.1).1.le ?_
        rw [hb.2, hβ]
        linarith [hm (S.adj_100 b).1]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 β (Finset.mem_filter.2 ⟨hn, rfl⟩)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (hw β hn).1.ne'
      · linarith
    · have ho : S.adj_100 β = β := by
        by_contra eva_108
        exact hn (by simp [FiniteFieldFamily.filtration_data_of_injective_cast, eva_108])
      rw [ho]
      exact hβ
  have hi : i ∈ {i | h i = h m} := key ▸ Set.mem_univ i
  have hj : j ∈ {i | h i = h m} := key ▸ Set.mem_univ j
  exact hi.trans hj.symm

theorem derivation_kernel_of_compatible_lifts (hc : S.LocalSiegelChart) (hw : ∀ β ∈ S.filtration_data_of_injective_cast, 0 < w β ∧ w (S.adj_100 β) = w β) :
    Module.finrank ℚ (LinearMap.ker (etale_solution_det S w)) ≤ 1 := by
  obtain ⟨i0⟩ := S.pos
  have eva_108 : (fun _ : S.ι => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e i0)
  have hle : LinearMap.ker (etale_solution_det S w) ≤ Submodule.span ℚ {fun _ : S.ι => (1 : ℚ)} := by
    intro h hh
    rw [Submodule.mem_span_singleton]
    refine ⟨h i0, funext fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact constant_of_etale_det_eq_zero S w hc hw (LinearMap.mem_ker.1 hh) i0 j
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton eva_108).le

theorem range_eq_image_of_joint_surjection (hc : S.LocalSiegelChart) (hw : ∀ β ∈ S.filtration_data_of_injective_cast, 0 < w β ∧ w (S.adj_100 β) = w β) :
    LinearMap.range (etale_solution_det S w) = LinearMap.ker (norm_sum_le_homogeneous_card S) := by
  obtain ⟨i0⟩ := S.pos
  apply Submodule.eq_of_le_of_finrank_le (weighted_sum_le_of_margin S w hw)
  have h1 := LinearMap.finrank_range_add_finrank_ker (etale_solution_det S w)
  have h2 := LinearMap.finrank_range_add_finrank_ker (norm_sum_le_homogeneous_card S)
  have h3 : LinearMap.range (norm_sum_le_homogeneous_card S) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single i0 c, ?_⟩
    show ∑ i, Pi.single i0 c i = c
    simp
  rw [h3, finrank_top, Module.finrank_self] at h2
  have h4 := derivation_kernel_of_compatible_lifts S w hc hw
  omega

end valuation_relation_of_mem_ker

theorem valuation_relation_of_mem_ker : bounded_embedding_agreement_condition := by
  intro L _ S w e hc hw he
  have hm : e ∈ LinearMap.ker (valuation_relation_of_mem_ker.norm_sum_le_homogeneous_card S) := he
  rw [← valuation_relation_of_mem_ker.range_eq_image_of_joint_surjection S w hc hw] at hm
  obtain ⟨h, hh⟩ := hm
  exact ⟨h, fun i => congrFun hh i⟩

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
