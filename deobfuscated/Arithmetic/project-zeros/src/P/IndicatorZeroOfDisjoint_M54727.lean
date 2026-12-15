module

public import P.TransformSubmoduleMono_M07586
public import P.NormKroneckerEqMul_M25147

@[expose] public section

open MeasureTheory
noncomputable section
namespace Ari_102.MatrixMeasure_10
universe u
open int_102 int_102.Sub Fin_101

variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {Ω : Type*} [MeasurableSpace Ω]
  (C : Fin_102 Ω (M.Sub Unit))

theorem projection_range_and_complement : ∃ e : Set Ω → M.toint_102.admissible_endomorphisms, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.transform_submodule (e E) ⊤ = C.cell E ∧ Sub.transform_submodule (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  exact ⟨fun E => if hE : MeasurableSet E then
    (exists_complementary_projection (C.cell_compl hE)).choose else 0,
    fun E hE => by simpa [hE] using (exists_complementary_projection (C.cell_compl hE)).choose_spec⟩

theorem endomorphism_ext_of_cells {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    {f g : M.toint_102.admissible_endomorphisms}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have hK : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      C.cell G ≤ Sub.transform_submodule_2 (f - g) ⊥ := fun G hG h₁ h₂ => Sub.le_iff_pointwise.2 fun x hx => by
    simpa [Sub.mem_transform_iff, funext_iff, sub_eq_zero] using fun _ => h G hG h₁ h₂ x hx
  have hs : ∀ A, MeasurableSet A → (A ⊆ E ∨ A ⊆ Eᶜ) → C.cell A ≤ Sub.transform_submodule_2 (f - g) ⊥ := by
    intro A hA h_loc_3018
    have h' : ∀ B ⊆ A, B ⊆ E ∨ B ⊆ Eᶜ := fun B hB => h_loc_3018.imp hB.trans hB.trans
    rw [← Set.inter_union_compl A F, C.cell_union _ _ (hA.inter hF) (hA.inter hF.compl)]
    exact sup_le (hK _ (hA.inter hF) (h' _ Set.inter_subset_left) (.inl Set.inter_subset_right))
      (hK _ (hA.inter hF.compl) (h' _ Set.inter_subset_left) (.inr Set.inter_subset_right))
  have htop : (⊤ : M.Sub Unit) ≤ Sub.transform_submodule_2 (f - g) ⊥ := by
    rw [← (C.cell_compl hE).sup_eq_top]
    exact sup_le (hs E hE (Or.inl le_rfl)) (hs _ hE.compl (Or.inr le_rfl))
  exact sub_eq_zero.1 (transform_top_eq_bot_iff.1 (le_bot_iff.1 ((Sub.transform_submodule_galois_connection _).le_iff_le.2 htop)))

section h_arg_8376
variable {C} {e : Set Ω → M.toint_102.admissible_endomorphisms} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.transform_submodule (e E) ⊤ = C.cell E ∧ Sub.transform_submodule (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem cell_projection_eq (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ E) : (e E).1 (x ()) = x () := by
  exact idempotent_fixes_image (he E hE).1
    ((he E hE).2.1 ▸ Sub.le_iff_pointwise.1 (C.cell_mono_of_ae_le hG hE h.eventuallyLE) hx) ()

theorem indicator_zero_of_disjoint (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ Eᶜ) : (e E).1 (x ()) = 0 := by
  exact orthogonal_endomorphism_kills_image (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2 ▸ Sub.le_iff_pointwise.1 (C.cell_mono_of_ae_le hG hE.compl h.eventuallyLE) hx) ()

theorem projection_univ_1 : e Set.univ = 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := he Set.univ MeasurableSet.univ
  refine ide_100 h₀ (one_mul 1) ?_ ?_
  · rw [h₁, C.cell_univ, Sub.transform_submodule_one]
  · rw [h₂, Set.compl_univ, C.cell_empty, sub_self, Sub.transform_zero]

theorem projection_inter (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  have hEF := hE.inter hF
  refine endomorphism_ext_of_cells C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  rcases h₂ with h₂ | h₂
  · rw [cell_projection_eq he hF hG hx h₂]
    rcases h₁ with h₁ | h₁
    · rw [cell_projection_eq he hEF hG hx (Set.subset_inter h₁ h₂), cell_projection_eq he hE hG hx h₁]
    · rw [indicator_zero_of_disjoint he hEF hG hx (h₁.trans (Set.compl_subset_compl.2 Set.inter_subset_left)),
        indicator_zero_of_disjoint he hE hG hx h₁]
  · rw [indicator_zero_of_disjoint he hF hG hx h₂, map_zero,
      indicator_zero_of_disjoint he hEF hG hx (h₂.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem projection_union_of_disjoint (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    e (E ∪ F) = e E + e F := by
  have hEF := hE.union hF
  refine endomorphism_ext_of_cells C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  rcases h₁ with h₁ | h₁
  · rw [cell_projection_eq he hEF hG hx (h₁.trans Set.subset_union_left), cell_projection_eq he hE hG hx h₁,
      indicator_zero_of_disjoint he hF hG hx (h₁.trans (Set.subset_compl_iff_disjoint_right.2 h)), add_zero]
  · rw [indicator_zero_of_disjoint he hE hG hx h₁, zero_add]
    rcases h₂ with h₂ | h₂
    · rw [cell_projection_eq he hEF hG hx (h₂.trans Set.subset_union_right), cell_projection_eq he hF hG hx h₂]
    · rw [indicator_zero_of_disjoint he hF hG hx h₂, indicator_zero_of_disjoint he hEF hG hx
        (Set.compl_union E F ▸ Set.subset_inter h₁ h₂)]

theorem compatible_iff_projection_invariant (S : M.Sub Unit) :
    C.filtration_pair_compatible_1 S ↔ ∀ E, MeasurableSet E → Sub.transform_submodule (e E) S ≤ S := by
  exact forall₂_congr fun E hE => by rw [invariant_iff_inf_sup_complement (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end h_arg_8376

end Ari_102.MatrixMeasure_10
