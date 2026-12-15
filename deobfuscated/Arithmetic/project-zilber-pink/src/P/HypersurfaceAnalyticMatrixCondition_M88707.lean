import P.FixedIffComplexEigenvector_M37063

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : IsHypersurfacePresentation} {y b : complex_coordinate_condition D.n ℝ} {w : complex_coordinate_condition D.n ℂ}

theorem hypersurface_analytic_matrix_condition : N.analytic_matrix_condition_17 := fun D => ⟨fun y h => by
  have p := mem_homogeneous_system_1 h
  have k : ∀ x ∈ D.X, ∃ b ∈ block_diagonal_adjoint D.L y, normalized_coordinate_ratio D.L y b = x := fun x m => (map_mem_valuation_subring_iff p).1.le ((orbit_eq_of_mem h).ge m)
  have c : Continuous D.pm := by
    have : Continuous D.complex_structure_intertwine := continuous_ad.comp (complexify_coordinates _).continuous_of_finiteDimensional
    unfold IsHypersurfacePresentation.pm
    fun_prop
  refine ⟨fun x m => ?_, fun x m => ?_⟩ <;> obtain ⟨b, q, rfl⟩ := k x m
  · have a := ContinuousAt.comp (f := fun x => D.pm x * D.pm y + (1 - D.pm x) * (1 - D.pm y))
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (projection_transition_det_ne_zero p q).isUnit.unit)) (by fun_prop)
    exact (((Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp
      (a.prodMk (c.matrix_mulVec continuous_const).continuousAt)).const_smul I).continuousWithinAt
  rw [normalized_pairing_eq p q]
  refine ⟨projection_of_neg_eigenvector (pairing_eigenvector_neg_imaginary q.1), period_uniformization_of_block_mem h q, projection_transition_det_ne_zero p q, fun O o => ?_⟩
  obtain ⟨O', o', s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 o
  have r : Filter.Tendsto (fun (ξ : complex_coordinate_condition D.n ℂ) i => (ξ i).re) (𝓝 (Lie.hermitian_pairing_eq_twice_norm_sq D.L y b)) (𝓝 b) :=
    Continuous.tendsto' (by fun_prop) _ _ (real_part_pairing_eq_1 y b)
  filter_upwards [nhdsWithin_le_nhds (r ((continuous_at_coordinate_ratio q).preimage_mem_nhds o')), nhdsWithin_le_nhds (r (eventually_mem_block_adjoint p q)),
    self_mem_nhdsWithin] with ξ a1 a2 a3
  obtain ⟨u, v⟩ := recover_negative_eigenvector_from_real_part (negative_eigenvector_of_projection_fixed p a3)
  exact ⟨_, s ⟨a1, (period_uniformization_of_block_mem h (a2 u)).1⟩, (normalized_pairing_eq p (a2 u)).trans v⟩, exp_ad_preserves_locus D⟩


end finite_scale_index.L
