import P.BihomogeneousAtlasHypotheses_M32477
import P.FilteredSpanBound_M78914
import P.LieWordBoundOfInjectiveSumElim_M66352

open MvPolynomial Set IsLocalRing

namespace ProjectiveVarieties_1.D

theorem finite_indices_of_atlas_valuation : BihomogeneousAtlasHypotheses → specialization_valuation_extension_condition → ideal_equality_of_residue_equality := by
  intro o exists_injective_matrix_extension N n d a b K _ _ O I local_congruence_of_intertwining _ q D G hG e
  have hI := ((o.exists_bihomogeneous_coordinates N n K I).1 d a b local_congruence_of_intertwining).2.1
  have le : gen G ≤ I.comap (map O.subtype) := Ideal.span_le.2 (range_subset_iff.2 fun j => (hG j).1)
  have h_loc_6023 : exists_nsmul_mem_lattice_span I = I := by
    have e : I = exists_nsmul_mem_lattice_span (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext local_congruence_of_intertwining.cut
    exact (congrArg exists_nsmul_mem_lattice_span e).trans ((o.sat N K _).2.1.trans e.symm)
  obtain ⟨t, ht⟩ := uniform_lie_comparison.fil_101 ((o.gen N _ _ (eval_eq_zero_of_aeval_eq_zero_of_indep (residue O) G)).2.1 (fun _ => D) fun j => (hG j).2.map _).1
  refine le_antisymm (fun f hf => Ideal.mem_comap.2 (h_loc_6023.le fun l => ?_)) fun f hf l => ⟨t, ?_⟩
  · obtain ⟨r, hr⟩ := hf l
    exact ⟨r, by simpa using Ideal.mem_comap.1 (le hr)⟩
  rw [← sum_homogeneousComponent f, Finset.mul_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨⟨W, hW⟩, -⟩ := exists_injective_matrix_extension N (t + i) K O I
  refine local_analytic_sublevel_bound_1.homogeneous_piece_bound_of_fg (Submodule.fg_span (finite_range W)) hW (fun g m => ⟨le m, ((o.gen N _ _ G).2.1 (fun _ => D) fun j => (hG j).2).1 g m _⟩) (fun g m => hI g m _)
    (fun g m => ((o.gen N _ _ G).2.2.2 _ (residue O)).1.le (ht _ (Nat.le_add_right t i) _ (e.ge ((o.sat N _ _).1 (Ideal.mem_map_of_mem _ ((hW g).1 m).1))) (((hW g).1 m).2.map _))) _
    ((hW _).2 ⟨?_, (isHomogeneous_X_pow l t).mul (homogeneousComponent_isHomogeneous i f)⟩)
  rw [map_mul, local_analytic_sublevel_bound_1.corrected_block_apply]
  exact I.mul_mem_left _ (hI _ hf i)

end ProjectiveVarieties_1.D
