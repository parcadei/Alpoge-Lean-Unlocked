module

public import P.PrimeListOfFinset_M74281
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.SquareCornerBounds_M94311

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem smul_apply_eq_zero {v : prime_residue_space_3 p} {l : ℕ} (c : witt_vector_ring p) (h : v l = 0) : (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem submodule_preorder_smul {v v' : prime_residue_space_3 p} {n : ℕ} (c : witt_vector_ring p) (h : v.SubmodulePreorder n v') : (c • v).SubmodulePreorder n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem apply_succ_sup_support (v : prime_residue_space_3 p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem prime_bound_of_digit_estimates (digits : exists_teichmuller_expansion_mod_pow) (zero : prime_finset_condition_5) (cancel : square_corner_estimate_1) (h_arg_6319 : finite_prime_bound_finset_condition)
    (differential_membership_iff : prime_list_of_finset) (exists_extension_of_basis_agreement : word_point_eq_of_residue_preorder) (base : local_prime_condition_of_gluing) (move : prime_subset_condition) (witt_transform_of_linear_independent : finite_prime_condition_19)
    (canonical_height_reduction_1 : coordinate_automorphism_fixes_glued_point) (h_arg_6108 : prime_set_bound) (profile_scale : transformed_unit_action_fixed_point_condition) (reachable_vertex_lift : mem_of_admissible_residue_vanishing) : congruence_lines_of_padic_word_evaluation := by
  intro lim weighted_idempotent_presentation trace_mul_nilpotent_eq_zero p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', local_prime_condition_3 O v j y → local_prime_condition_3 O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact SquareCornerBounds.exists_root_reflection_matrix _ le_rfl))
  let line : prime_residue_space_3 p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (local_prime_condition_3 O v j)
  have shear_eq_update : ∀ {v j y}, local_prime_condition_3 O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (local_prime_condition_3 O v j) ⟨y, hy⟩) hy
  have h_loc_1258 : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.SubmodulePreorder (m + 1) v' →
      O.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v) = O.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v') := fun v v' j h0 h_loc_23187 hc =>
    exists_extension_of_basis_agreement lim (differential_membership_iff digits) p m Ω κ X O _ _ (smul_apply_eq_zero _ h0) (smul_apply_eq_zero _ h_loc_23187) (submodule_preorder_smul _ hc)
  let C : ℕ → Set (prime_residue_space_3 p) := fun i => {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, local_prime_condition_3 O v j y ∧
    ∀ s : fib_100 p m, is_coordinate_automorphism s i → X.a s • y = y}
  have h_loc_10686 : ∀ i (v : prime_residue_space_3 p), v.admissible_residue → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have fixed_subfield : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have coordinate_expansion_condition : i ∈ ({0, i} : Finset ℕ) := by simp
    refine reachable_vertex_lift weighted_idempotent_presentation trace_mul_nilpotent_eq_zero p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (homogeneous_gluing_base_change a j), base lim p m Ω κ X O a j (hF 0 fixed_subfield) ha hj,
        fun s hs => canonical_height_reduction_1 p m Ω κ X s i a j (hF 0 fixed_subfield) (hF i coordinate_expansion_condition) hs⟩
    · intro v v' wed_100 h_loc_12629 h_loc_2012 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := wed_100 (h_loc_12629 0 fixed_subfield) (h_loc_12629 i coordinate_expansion_condition) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, h_loc_1258 v v' j (h_loc_12629 0 fixed_subfield) (h_loc_2012 0 fixed_subfield) hc]⟩, hs⟩
    · intro g v wed_100 h_loc_12629 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := wed_100 (h_loc_12629 0 fixed_subfield) (h_loc_12629 i coordinate_expansion_condition) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (h_loc_12629 0 fixed_subfield) (hg 0 fixed_subfield).1 (hg 0 fixed_subfield).2 hy, fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, h_arg_6108 p m g s i hs' (hg 0 fixed_subfield).1 (hg i coordinate_expansion_condition).1 (hg 0 fixed_subfield).2 (hg i coordinate_expansion_condition).2, map_mul,
        mul_smul, hs s hs']
    · intro a t v wed_100 h_loc_12629 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := wed_100 (h_loc_12629 0 fixed_subfield) (h_loc_12629 i coordinate_expansion_condition) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ fixed_subfield)
      have hai : a ≠ i := fun e => ha (e ▸ coordinate_expansion_condition)
      obtain ⟨y', hy', ht⟩ := witt_transform_of_linear_independent lim cancel h_arg_6319 p m Ω κ X O a t v j y ha0 (h_loc_12629 0 fixed_subfield) hj hy
      exact ⟨y', hy', fun s hs' => profile_scale lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.admissible_residue → j ≤ m + 1 → local_prime_condition_3 O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := h_loc_10686 _ v hu h0 (apply_succ_sup_support v) h0 (apply_succ_sup_support v) j hj
    rw [shear_eq_update hy]
    exact hy
  refine ⟨{
    toPadicWordEvaluation := O
    line := line
    congr := ?_
    int := ?_
    finsupp_eq := ?_
    prime_component_eq_1 := ?_
    swap := ?_
    support_condition := ?_
    sym_101 := ?_ }⟩
  · intro v v' j h0 h_loc_23187 hu hj hc
    have hg := good v j h0 hu hj
    exact (shear_eq_update (y := line v j) ⟨hg.1, by rw [hg.2, h_loc_1258 v v' j h0 h_loc_23187 hc]⟩).symm
  · intro a j h0 ha hj
    exact shear_eq_update (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (shear_eq_update (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := witt_transform_of_linear_independent lim cancel h_arg_6319 p m Ω κ X O a t v j _ ha h0 hj (good v j h0 hu hj)
    rw [shear_eq_update hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := h_loc_10686 i v hu h0 hi h0 hi j hj
    rw [shear_eq_update hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
