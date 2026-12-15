import P.PrimeQuotientSubstitutionRelations_M50856

open MeasureTheory Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

private theorem dense_iinter_of_is_open {Y : Type} [TopologicalSpace Y] {N : ℕ} (D : Fin N → Set Y)
    (hopen : ∀ γ, IsOpen (D γ)) (h_loc_17519 : ∀ γ, Dense (D γ)) : Dense (⋂ γ, D γ) := by
  have key : ∀ s : Finset (Fin N), IsOpen (⋂ γ ∈ s, D γ) ∧ Dense (⋂ γ ∈ s, D γ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hopen a).inter ih.1, (h_loc_17519 a).inter_of_isOpen_left ih.2 (hopen a)⟩
  simpa using (key Finset.univ).2

theorem differentiability_continuity_1 : local_derivative_bound_2 := by
  intro exists_bihomogeneous_coordinates n N X _ U V J hU hV
  obtain ⟨h_loc_16687, hconn⟩ := hU
  obtain ⟨-, -, -, -, -, hcont, hident, -⟩ := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U h_loc_16687
  choose h orbit_height h_mem_2487 _ using fun γ => (hV γ).2.2.1
  have eva_108 : ∀ γ, ∃ x ∈ U.Ω, h γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hV γ).2.1
    rw [h_mem_2487 γ] at hx
    exact ⟨x, hx⟩
  have house_zero_2 : ∀ γ, U.Ω ⊆ closure {x ∈ U.Ω | h γ x ≠ 0} ∧ volume (U.p '' {x ∈ U.Ω | h γ x = 0}) = 0 :=
    fun γ => hident hconn.isPreconnected (h γ) (orbit_height γ).1 (eva_108 γ)
  have hc : ∀ γ, ContinuousOn (h γ) U.Ω := fun γ => hcont _ (orbit_height γ).1
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null ?_ (measure_iUnion_null fun γ => (house_zero_2 γ).2)
    rintro _ ⟨x, ⟨hx, γ, h_mem_852⟩, rfl⟩
    refine mem_iUnion.2 ⟨γ, x, ⟨hx, ?_⟩, rfl⟩
    by_contra h0
    exact h_mem_852 (by rw [h_mem_2487 γ]; exact ⟨hx, h0⟩)
  · intro γ x hx
    rw [h_mem_2487 γ] at hx ⊢
    filter_upwards [self_mem_nhdsWithin, (hc γ x hx.1).eventually_ne hx.2] with y hy hy' using ⟨hy, hy'⟩
  · intro X' _ π e hπ z hz
    let D : Fin N → Set U.Ω := fun γ => {y | h γ y ≠ 0}
    have hopen : ∀ γ, IsOpen (D γ) := fun γ => isOpen_ne_fun (hc γ).domRestrict continuous_const
    have h_loc_17519 : ∀ γ, Dense (D γ) := fun γ =>
      Subtype.dense_iff.2 ((house_zero_2 γ).1.trans (closure_mono fun x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩))
    have h_mem_93 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω} := by
      refine (Subtype.dense_iff.1 (dense_iinter_of_is_open D hopen h_loc_17519)).trans (closure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, fun γ => by rw [h_mem_2487 γ]; exact ⟨y.2, mem_iInter.1 hy γ⟩⟩
    have is_unit_of_matrix_base_change := hπ.1.isLocalHomeomorphOn.map_nhds_eq hz
    have h_exists_106 := mem_closure_iff_frequently.1 (h_mem_93 hz)
    rw [← is_unit_of_matrix_base_change] at h_exists_106
    exact mem_closure_iff_frequently.2 (frequently_map.1 h_exists_106)

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
