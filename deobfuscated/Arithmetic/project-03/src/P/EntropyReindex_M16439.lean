module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800
public import P.ComponentSizeEqFilterRatio_M90108

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.AdicRealBound
open Finset Real
open scoped Classical

variable {Ω α : Type}

theorem uniform_fiber_mass_comparison (s t : Finset Ω) (polynomial_criterion_of_level_bounds : t ⊆ s) (Z : Ω → α) (z : α) :
    (AdicLiftingConditions.exists_uniform_eventual_bound s).analytic_component_size (fun ω => Z ω = z ∧ ω ∈ t) =
      (#t / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound t).analytic_component_size fun ω => Z ω = z := by
  rw [FiniteRealSums.component_size_eq_filter_ratio, FiniteRealSums.component_size_eq_filter_ratio]
  have key : (#(t.filter fun ω => Z ω = z) : ℝ) / #s =
      (#t / #s : ℝ) * (#(t.filter fun ω => Z ω = z) / #t) := by
    rcases Nat.eq_zero_or_pos #t with ht | ht
    · have : t = ∅ := card_eq_zero.1 ht
      simp [this]
    · have ht' : (#t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
  convert key using 3
  refine congrArg card ?_
  ext ω
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨polynomial_criterion_of_level_bounds h.1, h.2, h.1⟩⟩

theorem component_size_constant_fiber (t : Finset Ω) (ht : t.Nonempty) (Z : Ω → α) {S : Finset α} (hS : t.image Z ⊆ S) :
    ∑ z ∈ S, (AdicLiftingConditions.exists_uniform_eventual_bound t).analytic_component_size (fun ω => Z ω = z) = 1 := by
  simp only [FiniteRealSums.component_size_eq_filter_ratio, ← sum_div]
  have is_unit_of_matrix_base_change : ∀ ω ∈ t, Z ω ∈ S := fun ω hω => hS (mem_image_of_mem Z hω)
  have hcard : ∑ z ∈ S, (#(t.filter fun ω => Z ω = z) : ℝ) = #t := by
    exact_mod_cast (card_eq_sum_card_fiberwise is_unit_of_matrix_base_change).symm
  rw [hcard, div_self (by exact_mod_cast ht.card_pos.ne')]

theorem entropy_sdiff_bound (s t : Finset Ω) (polynomial_criterion_of_level_bounds : t ⊆ s) (Z : Ω → α) :
    (AdicLiftingConditions.exists_uniform_eventual_bound s).exists_uniform_residue_bound (fun ω => (Z ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound t).exists_uniform_residue_bound Z + (#(s \ t) / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound (s \ t)).exists_uniform_residue_bound Z +
        (AdicLiftingConditions.exists_uniform_eventual_bound s).exists_uniform_residue_bound (fun ω => decide (ω ∈ t)) := by
  set S := s.image Z
  rw [FiniteRealSums.entropy_eq_sum_neg_mul_log _ _ (s := S ×ˢ {true, false}) (by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨ω, hω, rfl⟩ := hx
      simp only [mem_product, mem_insert, mem_singleton]
      exact ⟨mem_image_of_mem Z hω, by cases decide (ω ∈ t) <;> simp⟩), sum_product,
    FiniteRealSums.entropy_eq_sum_neg_mul_log (AdicLiftingConditions.exists_uniform_eventual_bound s) (fun ω => decide (ω ∈ t)) (s := {true, false})
      (fun b _ => by cases b <;> simp)]
  have hdiff : s \ t ⊆ s := sdiff_subset
  have hT : ∀ z, ((AdicLiftingConditions.exists_uniform_eventual_bound s).analytic_component_size fun ω => (Z ω, decide (ω ∈ t)) = (z, true)) =
      (#t / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound t).analytic_component_size fun ω => Z ω = z := by
    intro z
    rw [← uniform_fiber_mass_comparison s t polynomial_criterion_of_level_bounds Z z]
    unfold AdicLiftingConditions.analytic_component_size
    exact sum_congr (by ext ω; simp) fun _ _ => rfl
  have hF : ∀ z, ((AdicLiftingConditions.exists_uniform_eventual_bound s).analytic_component_size fun ω => (Z ω, decide (ω ∈ t)) = (z, false)) =
      (#(s \ t) / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound (s \ t)).analytic_component_size fun ω => Z ω = z := by
    intro z
    rw [← uniform_fiber_mass_comparison s (s \ t) hdiff Z z]
    unfold AdicLiftingConditions.analytic_component_size
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_sdiff, AdicLiftingConditions.exists_uniform_eventual_bound, Prod.mk.injEq, decide_eq_false_iff_not]
    tauto
  have h_le_1328 : ((AdicLiftingConditions.exists_uniform_eventual_bound s).analytic_component_size fun ω => decide (ω ∈ t) = true) = #t / #s := by
    rw [FiniteRealSums.component_size_eq_filter_ratio]
    simp only [decide_eq_true_eq]
    have h_loc_2669 : (s.filter fun ω => ω ∈ t) = t := by
      ext ω
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨polynomial_criterion_of_level_bounds h, h⟩⟩
    rw [h_loc_2669]
  have h_finite_46 : ((AdicLiftingConditions.exists_uniform_eventual_bound s).analytic_component_size fun ω => decide (ω ∈ t) = false) = #(s \ t) / #s := by
    rw [FiniteRealSums.component_size_eq_filter_ratio]
    simp only [decide_eq_false_iff_not]
    have h_loc_2669 : (s.filter fun ω => ω ∉ t) = s \ t := by
      ext ω
      simp [mem_sdiff]
    rw [h_loc_2669]
  have shear_error_le_max : ∀ (u : Finset Ω), u ⊆ s → ∑ z ∈ S, negMulLog ((#u / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound u).analytic_component_size fun ω => Z ω = z) =
      (#u / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound u).exists_uniform_residue_bound Z + negMulLog (#u / #s : ℝ) := by
    intro u hus
    have h_subset_134 : (AdicLiftingConditions.exists_uniform_eventual_bound u).supp.image Z ⊆ S := image_subset_image hus
    rw [FiniteRealSums.entropy_eq_sum_neg_mul_log _ _ h_subset_134, mul_sum]
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul]
    rw [add_comm]
    congr 1
    rcases u.eq_empty_or_nonempty with hu | hu
    · simp [hu]
    · rw [component_size_constant_fiber u hu Z h_subset_134, one_mul]
  simp only [sum_insert (show true ∉ ({false} : Finset Bool) by simp), sum_singleton, hT, hF, h_le_1328, h_finite_46]
  rw [sum_add_distrib, shear_error_le_max t polynomial_criterion_of_level_bounds, shear_error_le_max (s \ t) hdiff]
  ring

theorem entropy_reindex {β : Type} (μ : AdicLiftingConditions Ω) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    μ.exists_uniform_residue_bound (fun ω => f (X ω)) = μ.exists_uniform_residue_bound X := by
  rw [FiniteRealSums.entropy_eq_sum_neg_mul_log μ (fun ω => f (X ω)) (s := (μ.supp.image X).image f) ?_,
    FiniteRealSums.entropy_eq_sum_neg_mul_log μ X (s := μ.supp.image X) ?_, sum_image fun x _ y _ h => hf h]
  · refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold AdicLiftingConditions.analytic_component_size
    exact sum_congr (by ext ω; simp [hf.eq_iff]) fun _ _ => rfl
  · intro y hy
    simp only [mem_image] at hy ⊢
    obtain ⟨ω, hω, rfl⟩ := hy
    exact ⟨ω, hω, rfl⟩
  · intro y hy
    simpa using hy

theorem joint_information_partition_bound {β : Type} (s t : Finset Ω) (polynomial_criterion_of_level_bounds : t ⊆ s) (X : Ω → α) (Y : Ω → β) :
    (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information X (fun ω => (Y ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound t).joint_information X Y + (#(s \ t) / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound (s \ t)).joint_information X Y := by
  unfold AdicLiftingConditions.joint_information
  have h_loc_20502 : (AdicLiftingConditions.exists_uniform_eventual_bound s).exists_uniform_residue_bound (fun ω => (X ω, (Y ω, decide (ω ∈ t)))) =
      (AdicLiftingConditions.exists_uniform_eventual_bound s).exists_uniform_residue_bound (fun ω => ((X ω, Y ω), decide (ω ∈ t))) := by
    have h := entropy_reindex (AdicLiftingConditions.exists_uniform_eventual_bound s) (fun ω => ((X ω, Y ω), decide (ω ∈ t)))
      (f := fun p : (α × β) × Bool => (p.1.1, (p.1.2, p.2)))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    exact h
  rw [h_loc_20502, entropy_sdiff_bound s t polynomial_criterion_of_level_bounds (fun ω => (X ω, Y ω)), entropy_sdiff_bound s t polynomial_criterion_of_level_bounds Y]
  ring

end Corollaries_1.SumProduct_1.AdicRealBound
