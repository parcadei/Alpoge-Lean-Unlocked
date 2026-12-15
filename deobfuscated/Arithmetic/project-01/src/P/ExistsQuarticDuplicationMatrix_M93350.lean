import P.WeightedIrreducibilityBounds_M10298
set_option autoImplicit false

open Module in
theorem CanonicalHeights_1.P.h_arg_14203.exists_quartic_duplication_matrix (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (mod : CanonicalHeights_1.uniform_valuative_condition) (height_estimate_of_valuation_family : CanonicalHeights_1.height_bound_by_coordinate_with_error) :
    field_tower_derivation_property fun k _ _ x _ => {a | LocalAutomorphismCompatibility k (x a) ∧ exists_ring_realization_of_stabilizer (ht ∘ x) a = 0}.Finite := by
  intro ι T D _ _ _ k R β x ξ τ M
  obtain ⟨L, G, eq, -, -⟩ := mod ι T D k R β x ξ τ M
  have u := (height_estimate_of_valuation_family ι T D k R β x ξ τ M L G eq).2
  generalize (exists_ring_maps_with_nilpotent_images 3 R : ℝ) * (ht (co L G) + 1) = U at u
  have := M.fd
  have : NumberField k := {}
  have d0 : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
  have f := Set.Finite.pi' fun _ : ι => NumberField.finite_setOfPred_logHeight₁_le k (U * finrank ℚ k)
  have ex : ∀ a, LocalAutomorphismCompatibility k (x a) ∧ exists_ring_realization_of_stabilizer (ht ∘ x) a = 0 → ∃ y : ι → k, HomogeneousEliminationData (x a) (fun i => y i) ∧ ∀ i, Height.logHeight₁ (y i) ≤ U * finrank ℚ k := by
    rintro a ⟨⟨y, m, c, c0, hc⟩, q⟩
    obtain ⟨j, eventually_eq_of_equal_invariants⟩ := Function.ne_iff.1 (eq.mem_of_coordinate_extension.ne a)
    have frame_residual : y j ≠ 0 := fun z => eventually_eq_of_equal_invariants (by rw [hc]; simp [z])
    have p : HomogeneousEliminationData (x a) fun i => y i / y j := ⟨c * y j, mul_ne_zero c0 frame_residual, funext fun i => by
      rw [hc]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
    refine ⟨fun i => ⟨_, div_mem (m i) (m j)⟩, p, fun i => ?_⟩
    rw [Height.logHeight₁_eq_logHeight, ← div_le_iff₀ d0, ← he _ k (algebraMap k Q)]
    refine ((hk ι (Fin 2) (fun i => y i / y j) _).2.2.2.2.2.1 fun l => .inr ?_).trans (((hk ι ι _ 0).2.1 _ p).ge.trans (by simpa [q] using u a))
    fin_cases l
    exacts [⟨i, 1, .one, by simp⟩, ⟨j, 1, .one, by simp [frame_residual]⟩]
  choose! y hy using ex
  refine Set.Finite.of_injOn (f := y) (t := {g | ∀ i, Height.logHeight₁ (g i) ≤ U * finrank ℚ k}) (fun a m => (hy a m).2)
    (fun a m b n q => M.inj a b ?_) f
  obtain ⟨c, c0, hc⟩ := (hy a m).1
  obtain ⟨c', c1, hc'⟩ := (hy b n).1
  exact ⟨c / c', div_ne_zero c0 c1, by rw [hc, hc', q, smul_smul, div_mul_cancel₀ _ c1]⟩
