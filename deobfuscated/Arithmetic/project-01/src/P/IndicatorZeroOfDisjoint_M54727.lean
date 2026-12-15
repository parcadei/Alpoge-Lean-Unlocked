module

public import P.TransformSubmoduleMono_M07586
public import P.NormKroneckerEqMul_M25147

@[expose] public section

open MeasureTheory
noncomputable section
namespace Ari_102.MatrixMeasure_10
universe u
open int_102 int_102.Sub Fin_101

variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : Fin_102 Ω (M.Sub Unit))

theorem projection_range_and_complement : ∃ e : Set Ω → M.toint_102.admissible_endomorphisms, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.transform_submodule (e E) ⊤ = C.cell E ∧ Sub.transform_submodule (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => exists_complementary_projection (C.cell_compl hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem endomorphism_ext_of_cells {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g : M.toint_102.admissible_endomorphisms}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ transform_submodule_2 (f - g) ⊥ :=
    fun G hG s t x hx => mem_transform_iff.2 (mem_bot_of_empty_variables.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have mat_110 : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ transform_submodule_2 (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.cell_union _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← transform_top_eq_bot_iff, ← le_bot_iff, transform_submodule_galois_connection, ← (C.cell_compl hE).sup_eq_top]
  exact sup_le (mat_110 E hE (.inl subset_rfl)) (mat_110 _ hE.compl (.inr subset_rfl))

section h_arg_8376
variable {C} {e : Set Ω → M.toint_102.admissible_endomorphisms} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.transform_submodule (e E) ⊤ = C.cell E ∧ Sub.transform_submodule (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem cell_projection_eq (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  idempotent_fixes_image (he E hE).1 ((he E hE).2.1.ge (C.cell_mono_of_ae_le hG hE h.eventuallyLE hx)) ()

theorem indicator_zero_of_disjoint (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  orthogonal_endomorphism_kills_image (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.cell_mono_of_ae_le hG hE.compl h.eventuallyLE hx)) ()

theorem projection_univ_1 : e Set.univ = 1 :=
  endomorphism_ext_of_cells C .univ .univ fun G hG _ _ _ hx => cell_projection_eq he .univ hG hx G.subset_univ

theorem projection_inter (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine endomorphism_ext_of_cells C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [cell_projection_eq he hF hG hx t]
    obtain s | s := s
    · rw [cell_projection_eq he hE hG hx s, cell_projection_eq he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [indicator_zero_of_disjoint he hE hG hx s,
        indicator_zero_of_disjoint he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [indicator_zero_of_disjoint he hF hG hx t, map_zero,
      indicator_zero_of_disjoint he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem projection_union_of_disjoint (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine endomorphism_ext_of_cells C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [cell_projection_eq he hE hG hx s, indicator_zero_of_disjoint he hF hG hx (s.trans h.subset_compl_right), add_zero,
      cell_projection_eq he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [indicator_zero_of_disjoint he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [cell_projection_eq he hF hG hx t, cell_projection_eq he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [indicator_zero_of_disjoint he hF hG hx t, indicator_zero_of_disjoint he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem compatible_iff_projection_invariant (S : M.Sub Unit) : C.filtration_pair_compatible_1 S ↔ ∀ E, MeasurableSet E → Sub.transform_submodule (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [invariant_iff_inf_sup_complement (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end h_arg_8376

end Ari_102.MatrixMeasure_10
