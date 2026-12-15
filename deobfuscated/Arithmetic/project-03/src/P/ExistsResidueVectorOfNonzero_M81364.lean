module
public import P.FiberEntropyFormula_M16015

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.AdicLiftingConditions.FiniteRealSums_2
open Finset Real
open scoped Classical
variable {Ω α G : Type}

def conditional_weight (μ : AdicLiftingConditions Ω) (x : Ω → G) (al : Ω → α) (g : G) (a : α) : ℝ :=
  μ.analytic_component_size (fun ω => x ω = g ∧ al ω = a) / μ.analytic_component_size (fun ω => al ω = a)

def conditional_representative [Nonempty G] (μ : AdicLiftingConditions Ω) (x : Ω → G) (al : Ω → α) (a : α) : G :=
  if h : (μ.supp.image x).Nonempty then
    Classical.choose (Finset.exists_max_image _ (fun g => conditional_weight μ x al g a) h)
  else Classical.arbitrary G

def exists_residue_vector_of_nonzero [Nonempty G] (μ : AdicLiftingConditions Ω) (x : Ω → G) (al : Ω → α) (a : α) : ℝ :=
  1 - conditional_weight μ x al (conditional_representative μ x al a) a


theorem sum_joint_mass_le_marginal {μ : AdicLiftingConditions Ω} (hw : ∀ ω, 0 ≤ μ.w ω) (x : Ω → G) (al : Ω → α) (T : Finset G) (a : α) :
    ∑ g ∈ T, μ.analytic_component_size (fun ω => x ω = g ∧ al ω = a) ≤ μ.analytic_component_size (fun ω => al ω = a) := by
  have is_unit_of_matrix_base_change : ∀ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), x ω ∈ T := by
    intro ω h; simp only [mem_filter] at h; exact h.2.2
  calc ∑ g ∈ T, μ.analytic_component_size (fun ω => x ω = g ∧ al ω = a)
      = ∑ g ∈ T, ∑ ω ∈ (μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T)).filter (fun ω => x ω = g), μ.w ω := by
        refine Finset.sum_congr rfl fun g hg => ?_
        unfold analytic_component_size
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3, h2 ▸ hg⟩, h2⟩
        · rintro ⟨⟨h1, h3, _⟩, h2⟩; exact ⟨h1, h2, h3⟩
    _ = ∑ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), μ.w ω := Finset.sum_fiberwise_of_maps_to is_unit_of_matrix_base_change _
    _ ≤ μ.analytic_component_size (fun ω => al ω = a) := by
        unfold analytic_component_size
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω h; simp only [mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩

theorem mass_eq_sum_fiber_mass (μ : AdicLiftingConditions Ω) (al : Ω → α) (E : Ω → Prop) :
    μ.analytic_component_size E = ∑ a ∈ μ.supp.image al, μ.analytic_component_size (fun ω => E ω ∧ al ω = a) := by
  have is_unit_of_matrix_base_change : ∀ ω ∈ μ.supp.filter E, al ω ∈ μ.supp.image al := by
    intro ω h; simp only [mem_filter] at h; exact mem_image_of_mem al h.1
  unfold analytic_component_size
  rw [← Finset.sum_fiberwise_of_maps_to is_unit_of_matrix_base_change μ.w]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω; simp only [mem_filter]; tauto

variable [Nonempty G] (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (x : Ω → G) (al : Ω → α)
include hμ

omit [Nonempty G] in
theorem weight_mem_unit_interval (g : G) (a : α) : 0 ≤ conditional_weight μ x al g a ∧ conditional_weight μ x al g a ≤ 1 := by
  refine ⟨div_nonneg (FiniteLogSums_4.component_size_nonneg μ hμ.1 _) (FiniteLogSums_4.component_size_nonneg μ hμ.1 _), ?_⟩
  have := sum_joint_mass_le_marginal hμ.1 x al {g} a
  rw [Finset.sum_singleton] at this
  exact div_le_one_of_le₀ this (FiniteLogSums_4.component_size_nonneg μ hμ.1 _)

omit [Nonempty G] in
theorem sum_point_mass_le_one (T : Finset G) (a : α) : ∑ g ∈ T, conditional_weight μ x al g a ≤ 1 := by
  unfold conditional_weight
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sum_joint_mass_le_marginal hμ.1 x al T a) (FiniteLogSums_4.component_size_nonneg μ hμ.1 _)

omit [Nonempty G] in
theorem joint_mass_pos {ω : Ω} (h : ω ∈ μ.supp) (hw : 0 < μ.w ω) : 0 < conditional_weight μ x al (x ω) (al ω) := by
  exact div_pos (lt_of_lt_of_le hw (FiniteLogSums_4.weight_le_component_size μ hμ.1 h (E := fun ω' => x ω' = x ω ∧ al ω' = al ω) ⟨rfl, rfl⟩))
    (lt_of_lt_of_le hw (FiniteLogSums_4.weight_le_component_size μ hμ.1 h (E := fun ω' => al ω' = al ω) rfl))

omit hμ in
theorem conditional_weight_le_one_sub_max {ω : Ω} (h : ω ∈ μ.supp) :
    conditional_weight μ x al (x ω) (al ω) ≤ 1 - exists_residue_vector_of_nonzero μ x al (al ω) := by
  have eva_108 : (μ.supp.image x).Nonempty := ⟨x ω, mem_image_of_mem x h⟩
  unfold exists_residue_vector_of_nonzero conditional_representative
  simp only [eva_108, ↓reduceDIte, sub_sub_cancel]
  exact (Classical.choose_spec (Finset.exists_max_image _ (fun g => conditional_weight μ x al g (al ω)) eva_108)).2 (x ω)
    (mem_image_of_mem x h)

theorem point_mass_le_marginal {ω : Ω} (hx : x ω ≠ conditional_representative μ x al (al ω)) :
    conditional_weight μ x al (x ω) (al ω) ≤ exists_residue_vector_of_nonzero μ x al (al ω) := by
  have := sum_point_mass_le_one μ hμ x al {x ω, conditional_representative μ x al (al ω)} (al ω)
  rw [Finset.sum_pair hx] at this
  unfold exists_residue_vector_of_nonzero
  linarith

theorem sum_exception_indicator_eq_mass (S : α → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if S (al ω) then exists_residue_vector_of_nonzero μ x al (al ω) else 0) =
      μ.analytic_component_size (fun ω => S (al ω) ∧ x ω ≠ conditional_representative μ x al (al ω)) := by
  rw [FiniteLogSums_4.sum_weights_eq_sum_fibers μ al (fun a => if S a then exists_residue_vector_of_nonzero μ x al a else 0),
    mass_eq_sum_fiber_mass μ al]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hS : S a
  · simp only [hS, ↓reduceIte]
    have hsplit : μ.analytic_component_size (fun ω => al ω = a) = μ.analytic_component_size (fun ω => x ω = conditional_representative μ x al a ∧ al ω = a) +
        μ.analytic_component_size (fun ω => (S (al ω) ∧ x ω ≠ conditional_representative μ x al (al ω)) ∧ al ω = a) := by
      unfold analytic_component_size
      rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter fun ω => al ω = a)
        (fun ω => x ω = conditional_representative μ x al a)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, rfl⟩, h2⟩; exact ⟨h1, ⟨hS, h2⟩, rfl⟩
        · rintro ⟨h1, ⟨_, h2⟩, rfl⟩; exact ⟨⟨h1, rfl⟩, h2⟩
    have hm := FiniteLogSums_4.component_size_nonneg μ hμ.1 (fun ω => x ω = conditional_representative μ x al a ∧ al ω = a)
    have hr := FiniteLogSums_4.component_size_nonneg μ hμ.1 (fun ω => (S (al ω) ∧ x ω ≠ conditional_representative μ x al (al ω)) ∧ al ω = a)
    unfold exists_residue_vector_of_nonzero conditional_weight
    rcases eq_or_ne (μ.analytic_component_size fun ω => al ω = a) 0 with h0 | h0
    · rw [h0, zero_mul]; linarith
    · have : μ.analytic_component_size (fun ω => al ω = a) * (1 - μ.analytic_component_size (fun ω => x ω = conditional_representative μ x al a ∧ al ω = a) /
          μ.analytic_component_size (fun ω => al ω = a)) =
          μ.analytic_component_size (fun ω => al ω = a) - μ.analytic_component_size (fun ω => x ω = conditional_representative μ x al a ∧ al ω = a) := by
        field_simp
      linarith
  · simp only [hS, ↓reduceIte, mul_zero]
    unfold analytic_component_size
    refine (Finset.sum_eq_zero fun ω h => ?_).symm
    simp only [mem_filter] at h
    exact absurd (h.2.2 ▸ h.2.1.1) hS
