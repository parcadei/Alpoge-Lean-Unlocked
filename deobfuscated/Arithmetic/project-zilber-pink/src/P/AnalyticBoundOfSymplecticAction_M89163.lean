import P.RationalBoxApproximation_M64158

set_option autoImplicit false
namespace differential_continuity_condition.analytic_map_differential_bound
open differential_continuity_condition.OrthogonalCoordinateConditions Set

theorem analytic_bound_of_symplectic_action (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) : analytic_map_differential_bound := by
  intro A X S D 𝓕 is_subalgebra_orbit_image hN hS0 hS hD h
  obtain ⟨ist_101, -, -, fou_104, -⟩ := n1 A X 𝓕 hN
  have cS : Closed_1 X 𝓕 S := (hS0.1 S hS).1
  have h_loc_2323 : D ⊆ X := fun x hx => cS.elim fun T u => (u.2.subset (hD hx)).1
  have exi_145 : ∀ Z, Closed_1 X 𝓕 Z → Closed_1 D 𝓕 (Z ∩ D) := fun Z ⟨T, t, e⟩ =>
    ⟨T, t, Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩, fun u => ⟨e.superset ⟨h_loc_2323 u.1, u.2⟩, u.1⟩⟩⟩
  have up : ∀ Y, Closed_1 D 𝓕 Y → ∃ Z, Closed_1 X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D = Y := fun Y ⟨T, t, e⟩ =>
    ⟨{p ∈ X | ∀ f ∈ T, f p = 0} ∩ S, ist_101 _ _ ⟨T, t, rfl⟩ cS, inter_subset_right, Set.ext fun x =>
      ⟨fun u => e.superset ⟨u.2, u.1.1.2⟩, fun u => ⟨⟨⟨h_loc_2323 (e.subset u).1, (e.subset u).2⟩, hD (e.subset u).1⟩, (e.subset u).1⟩⟩⟩
  have le : ∀ {Z Z'}, Closed_1 X 𝓕 Z → Closed_1 X 𝓕 Z' → Z ⊆ S → (Z ∩ D ⊆ Z' ∩ D ↔ Z ⊆ Z') := fun a b c =>
    ⟨fun u => h _ _ a b c (u.trans inter_subset_left), fun u => inter_subset_inter_left _ u⟩
  have lt : ∀ {Z Z'}, Closed_1 X 𝓕 Z → Closed_1 X 𝓕 Z' → Z ⊆ S → Z' ⊆ S → (Z ∩ D ⊂ Z' ∩ D ↔ Z ⊂ Z') := fun a b c d =>
    and_congr (le a b c) (not_congr (le b a d))
  have s1 : ∀ W, matrix_domain_condition X 𝓕 W → W ⊆ S → matrix_domain_condition D 𝓕 (W ∩ D) := fun W w c =>
    ⟨exi_145 W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 hN.empty c (not_nonempty_iff_eq_empty.1 u).subset hx,
      fun Y Z y z u => by
        obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, -, rfl⟩ := up Y y
        obtain ⟨Z, map_zeta_ratio_inv_action, -, rfl⟩ := up Z z
        exact (w.2.2 Y Z mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action (h W _ w.1 (hN.union _ _ mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action) c
          (u.trans (union_subset_union inter_subset_left inter_subset_left)))).imp
            (inter_subset_inter_left _) (inter_subset_inter_left _)⟩
  have s2 : ∀ Y, matrix_domain_condition D 𝓕 Y → ∃ W, matrix_domain_condition X 𝓕 W ∧ W ⊆ S ∧ W ∩ D = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.mono inter_subset_left, fun Y Z a b u => (y.2.2 _ _ (exi_145 Y a) (exi_145 Z b) fun x hx =>
      (u hx.1).imp (fun v => ⟨v, hx.2⟩) fun v => ⟨v, hx.2⟩).imp (le w a c).1 (le w b c).1⟩, c, rfl⟩
  have ch : ∀ Z, Closed_1 X 𝓕 Z → Z ⊆ S → exists_convex_interpolation_data D 𝓕 (Z ∩ D) = exists_convex_interpolation_data X 𝓕 Z := fun Z z c => Set.ext fun n =>
    ⟨fun ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ => by
      choose W tez_100 twm_100 analytic_tensor_entry using fun i => s2 _ (mul_106 i).1
      exact ⟨W, fun i i' u => (lt (tez_100 i).1 (tez_100 i').1 (twm_100 i) (twm_100 i')).1 (by rw [analytic_tensor_entry, analytic_tensor_entry]; exact shifted_commutator_sandwich_eq_zero u),
        fun i => ⟨tez_100 i, (le (tez_100 i).1 z (twm_100 i)).1 (by rw [analytic_tensor_entry]; exact (mul_106 i).2)⟩⟩,
    fun ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ => ⟨fun i => k i ∩ D, fun i i' u => (lt (mul_106 i).1.1 (mul_106 i').1.1 ((mul_106 i).2.trans c)
      ((mul_106 i').2.trans c)).2 (shifted_commutator_sandwich_eq_zero u), fun i => ⟨s1 _ (mul_106 i).1 ((mul_106 i).2.trans c), inter_subset_inter_left _ (mul_106 i).2⟩⟩⟩
  have mollify_support_and_fderiv : ∀ Z, Closed_1 X 𝓕 Z → Z ⊆ S → dim D 𝓕 (Z ∩ D) = dim X 𝓕 Z := fun Z z c => congrArg sSup (ch Z z c)
  have transfer_definable_iff_from_distinguished_model : ∀ W, matrix_domain_condition X 𝓕 W → W ⊆ S →
      local_derivation_defect D 𝓕 (fun Y => ∃ T, is_subalgebra_orbit_image T ∧ T ⊆ S ∧ Y = T ∩ D) (W ∩ D) = local_derivation_defect X 𝓕 is_subalgebra_orbit_image W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, matrix_submodule_bound_combined⟩ := hS0.2 W w
    have residue_parameter_endomorphism : T ⊆ S := matrix_submodule_bound_combined ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, (∃ T, is_subalgebra_orbit_image T ∧ T ⊆ S ∧ Y = T ∩ D) ∧ W ∩ D ⊆ Y ∧ dim D 𝓕 Y = n} (dim X 𝓕 T) :=
      ⟨⟨_, ⟨T, t1, residue_parameter_endomorphism, rfl⟩, inter_subset_inter_left _ t2, mollify_support_and_fderiv T (hS0.1 T t1).1 residue_parameter_endomorphism⟩, by
        rintro _ ⟨_, ⟨T', u1, mem_subfield_of_algebraic_sequence, rfl⟩, triple_sub_one_mul_eq_zero, rfl⟩
        rw [mollify_support_and_fderiv T' (hS0.1 T' u1).1 mem_subfield_of_algebraic_sequence]
        exact fou_104 _ _ (matrix_submodule_bound_combined ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 triple_sub_one_mul_eq_zero⟩)⟩
    have b : IsLeast {n | ∃ T, is_subalgebra_orbit_image T ∧ W ⊆ T ∧ dim X 𝓕 T = n} (dim X 𝓕 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, mem_subfield_of_algebraic_sequence, rfl⟩; exact fou_104 _ _ (matrix_submodule_bound_combined ⟨u1, mem_subfield_of_algebraic_sequence⟩)⟩
    unfold local_derivation_defect
    rw [a.csInf_eq, b.csInf_eq, mollify_support_and_fderiv W w.1 c]
  have continuous_dbar_norm_sq_sum : exists_convex_interpolation_data D 𝓕 D = exists_convex_interpolation_data X 𝓕 S := (congrArg _ (inter_eq_right.2 hD).symm).trans (ch S cS subset_rfl)
  refine ⟨⟨empty_inter D ▸ exi_145 ∅ hN.empty, fun Y Z y z => ?_, fun 𝒞 ⟨Y, hY⟩ c => ?_, ?_⟩, s1, continuous_dbar_norm_sq_sum, ⟨?_, fun Y y => ?_⟩,
    fun o V v => ?_⟩
  · obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, -, rfl⟩ := up Y y
    obtain ⟨Z, map_zeta_ratio_inv_action, -, rfl⟩ := up Z z
    rw [← union_inter_distrib_right]
    exact exi_145 _ (hN.union _ _ mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action)
  · obtain ⟨Z, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩, m⟩ := hN.wf {Z | Closed_1 X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D ∈ 𝒞}
      ((up Y (c Y hY)).elim fun Z u => ⟨Z, u.1, u.2.1, by rw [u.2.2]; exact hY⟩) fun _ u => u.1
    refine ⟨Z ∩ D, unit_equation_ratio_height_le, fun Y' y u => ?_⟩
    obtain ⟨Z', a, b, rfl⟩ := up Y' (c Y' y)
    exact inter_subset_inter_left _ (m ⟨a, b, y⟩ ((le a map_zeta_ratio_inv_action b).1 u))
  · show BddAbove (exists_convex_interpolation_data D 𝓕 D)
    rw [continuous_dbar_norm_sq_sum]
    refine BddAbove.mono (t := exists_convex_interpolation_data X 𝓕 X) ?_ hN.bdd
    rintro n ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩
    exact ⟨k, shifted_commutator_sandwich_eq_zero, fun i => ⟨(mul_106 i).1, (mul_106 i).2.trans fun x hx => cS.elim fun T u => (u.2.subset hx).1⟩⟩
  · rintro _ ⟨T, t1, t2, rfl⟩
    exact s1 T (hS0.1 T t1) t2
  · obtain ⟨W, w, c, rfl⟩ := s2 Y y
    obtain ⟨T, ⟨t1, t2⟩, matrix_submodule_bound_combined⟩ := hS0.2 W w
    refine ⟨T ∩ D, ⟨⟨T, t1, matrix_submodule_bound_combined ⟨hS, c⟩, rfl⟩, inter_subset_inter_left _ t2⟩, ?_⟩
    rintro _ ⟨⟨T', u1, mem_subfield_of_algebraic_sequence, rfl⟩, triple_sub_one_mul_eq_zero⟩
    exact inter_subset_inter_left _ (matrix_submodule_bound_combined ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 triple_sub_one_mul_eq_zero⟩)
  · obtain ⟨V, v1, v2, rfl⟩ := s2 V v
    refine ((o V v1).image (· ∩ D)).subset fun Y y => ?_
    obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
    refine ⟨W, ⟨w, (le w.1 v1.1 c).1 y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
    rw [← transfer_definable_iff_from_distinguished_model W w c, ← transfer_definable_iff_from_distinguished_model W' w' (u'.trans v2)]
    exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (inter_subset_inter_left _ u')

end differential_continuity_condition.analytic_map_differential_bound
