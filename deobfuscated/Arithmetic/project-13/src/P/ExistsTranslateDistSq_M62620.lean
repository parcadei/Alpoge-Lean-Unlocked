import P.AssemblePadicTermsAppend_M84916
import P.MatrixBoundsOfEntrywiseApprox_M33362
import P.LiftedBasisScaleColumn_M14970

section

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace transformed_unit_action_fixed_point_condition

variable {p m : ℕ}

theorem stabilizer_fixes_lie_equations {s : fib_100 p m} {i a : ℕ} (hs : is_coordinate_automorphism s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (lie_preservation_equations a) =
    lie_preservation_equations a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem congruence_fixes_hyperplane {s : fib_100 p m} {i a : ℕ} (hs : is_coordinate_automorphism s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    aeval_preserves_congruence s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [congruence_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (lie_preservation_equations _) = lie_preservation_equations l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ}

theorem translate_level_set_eq_self (X : EquivariantPrimeFamily m Ω κ) {s : fib_100 p m} {i a : ℕ} (hs : is_coordinate_automorphism s i) (ha0 : a ≠ 0)
    (hai : a ≠ i) :
    X.translate_level_set s (X.padic_value_prime_zpow a) = X.padic_value_prime_zpow a := by
  refine Sig_100.ext ?_ ?_
  · change X.act.adjoint_sub_eq_smul_imaginary_unit s (X.padic_value_prime_zpow a).up = (X.padic_value_prime_zpow a).up
    rw [X.padic_value_prime_zpow_up, X.modular_action_equivariance s _ (.inl (Submodule.fg_span_singleton _)), map_aeval_eq_zero_of_ker_le, map_span_eq_span_image,
        Set.image_singleton,
      stabilizer_fixes_lie_equations hs ha0 hai]
  · change X.act.adjoint_sub_eq_smul_imaginary_unit s (X.padic_value_prime_zpow a).exi_145 = (X.padic_value_prime_zpow a).exi_145
    rw [X.prime_power_component_eq_zeta, X.modular_action_equivariance s _ (.inr (FinitelySupportedSubmodules.hyp_stabilizer_finite_index a)), congruence_fixes_hyperplane hs ha0 hai]

end transformed_unit_action_fixed_point_condition

open transformed_unit_action_fixed_point_condition in
theorem prime_finset_estimate_holds : transformed_unit_action_fixed_point_condition := by
  intro h_loc_4797 p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y =
      unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y := fun D => by
    rw [smul_smul, X.torsion_action_translate, translate_level_set_eq_self X hs ha0 hai, mul_smul, hy]
  have hT' : filtration_converges_at_prime p (fun D => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((h_loc_4797 p Ω _).2.1 _ _ hT hT').symm

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def prime_residue_condition_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ)
    (X : EquivariantPrimeFamily m Ω κ) (Λ : CongruenceLineFamily X) (s : fib_100 p m) (i : ℕ)
  (v : prime_residue_space_3 p) (j : ℕ), is_coordinate_automorphism s i → v 0 = 0 → v i = 0 → v.admissible_residue → j ≤ m + 1 →
  X.Over {N | fiber_irreducibility_condition 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations i) (m + 1 - j))) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i)) =
      X.a s • Λ.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i))

def prime_residue_estimate : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : fib_100 p m, is_coordinate_automorphism s i

def prime_residue_constraint : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : fib_100 p m) (v : prime_residue_space_3 p) (i : ℕ),
    v 0 = 0 →
  g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 → v.admissible_residue →
  (fiber_action g v) 0 = 0 ∧ (fiber_action g v).admissible_residue ∧
      ((∀ l, v l ≠ 0 → g.1 (lie_preservation_equations l) i = 0) → (fiber_action g v) i = 0) ∧
    ∀ c : witt_vector_ring p, fiber_action g (c • v) = c • fiber_action g v

def exists_fixed_index_outside_finset : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (m : ℕ) (ι : ℕ ↪ ℕ)
    (h : configuration_permutation_subgroup) (L : Finset ℕ),
  ∃ i ∉ L, prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (lie_preservation_equations i) ∧ ∀ x : W.M.F,
      PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} x → h • x = x

def weighted_chart_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense]
    (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} (S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) k)) ∧
      PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} (S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)))

def prime_residue_condition_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense]
    (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : configuration_permutation_subgroup) (a a' : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ), matrix_absolute_value_condition_1 a → matrix_absolute_value_condition_1 a' → j ≤ m + 1 → prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι a) =
      exists_valuation_comparison_family ι a' →
    h • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a j) = S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a' j)

def exists_padic_term_list : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : prime_residue_space_3 p),
  ∃ u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 =
      (p : ZMod (p ^ (m + 1))) ^ c • lie_preservation_equations k) ∧
    (assemble_padic_terms u).SubmodulePreorder (m + 1) w

def residue_fiber_error_reduction : Prop := exists_teichmuller_expansion_mod_pow → exists_padic_term_list

def residue_span_estimate : Prop := block_witt_lift_support_condition → prime_residue_condition_19 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ)
  (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ),
      (∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) →
  ∀ (h : configuration_permutation_subgroup) (g s : fib_100 p m) (i E : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)), is_coordinate_automorphism s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι l.1) =
        exists_valuation_comparison_family ι (g.1 l.1)) →
    prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (lie_preservation_equations i) →
            (∀ x : W.M.F, PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} x → h • x = x) →
    h • induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E u) = induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E (u.map fun l => (g.1 l.1, l.2)))

def prime_residue_relation_1 : Prop :=
  prime_measure_square_corner_bounds → exists_padic_term_list → residue_span_estimate → block_witt_lift_support_condition → prime_residue_condition_19 → ∀ (p : ℕ) [Fact p.Prime]
      [NeZero p] (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ)
  (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ),
      (∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) →
  ∀ (O : PadicWordEvaluation X) (h : configuration_permutation_subgroup) (g s : fib_100 p m) (i : ℕ) (w : prime_residue_space_3 p), is_coordinate_automorphism s i → i ≠ 0 → w 0 =
      0 → w i = 0 →
    g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (lie_preservation_equations l) i = 0 ∧ prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (g.1 (lie_preservation_equations l))) →
    prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (lie_preservation_equations i) →
            (∀ x : W.M.F, PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} x → h • x = x) →
    h • induced_element_map hφ (X.a s • O.pt w) = induced_element_map hφ (X.a s • O.pt (fiber_action g w))

def prime_residue_compatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense]
    (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ)
  (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ),
      (∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : Sig_100 W.M), X.Over {N | fiber_irreducibility_condition 1 i N} y →
      PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} n.up →
    PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} n.exi_145 → n.weighted_witt_matrix_condition (induced_element_map hφ y)

def configuration_action_preservation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (h : configuration_permutation_subgroup),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : Sig_100 W.M) (x : W.M.F), h • n.up = n.up → h • n.exi_145 = n.exi_145 → n.weighted_witt_matrix_condition x → n.weighted_witt_matrix_condition (h • x)

def prime_residue_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense]
    (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : Sig_100 W.M, PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} n.up → PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} n.exi_145 →
      n.weighted_witt_matrix_condition x ∧ n.weighted_witt_matrix_condition y) →
    (x ⊞₂ S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) k)) ⊞₂ S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) =
      (y ⊞₂ S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) k)) ⊞₂ S.blo_106 (recursive_weight_bound U) lam ι
          (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) → x = y

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

private theorem smul_coordinate_eq_zero {p : ℕ} [Fact p.Prime] {v : prime_residue_space_3 p} {l : ℕ} (c : witt_vector_ring p)
    (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem coordinate_ne_zero_of_smul_ne_zero {p : ℕ} [Fact p.Prime] {v : prime_residue_space_3 p} {l : ℕ} {c : witt_vector_ring p}
    (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (smul_coordinate_eq_zero c e)

theorem prime_residue_conditions_combined (nonproportional_of_distinct_unit_residues : prime_residue_condition_14) (h_arg_5901 : prime_residue_estimate) (h_arg_1793 : prime_residue_constraint) (fname : exists_fixed_index_outside_finset)
    (h_arg_5539 : weighted_chart_condition) (h_arg_10872 : prime_residue_condition_19) (differential_membership_iff : exists_padic_term_list) (h_arg_7974 : residue_span_estimate)
    (h_arg_10801 : prime_residue_relation_1)
    (hz : block_witt_lift_support_condition) (h_arg_978 : prime_residue_compatibility) (h_arg_14200 : configuration_action_preservation) (h_arg_11721 : prime_residue_bound) :
        residue_subgroup_condition := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh h_cont_63
  obtain ⟨i, h_loc_23611, h_loc_8305, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (lie_preservation_equations l)).support))
  have mul_vec_mem_kernel : i ≠ 0 := fun e => h_loc_23611 (e ▸ Finset.mem_insert_self _ _)
  have h_loc_18471 : v i = 0 := by
    by_contra eva_108
    exact h_loc_23611 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 eva_108)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (lie_preservation_equations l) i = 0 := fun l hl => by
    by_contra eva_108
    exact h_loc_23611 (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 eva_108⟩)))
  obtain ⟨s, hs⟩ := h_arg_5901 p m i
  obtain ⟨h_loc_23187, hu', hi', aeval_smul_of_homogeneous_2⟩ := h_arg_1793 p m g v i h0 hg0 hgh hu
  obtain ⟨exists_invariant_of_bounded_degree, e1⟩ := nonproportional_of_distinct_unit_residues p m Ω κ X Λ s i v j hs h0 h_loc_18471 hu hj
  obtain ⟨h_loc_9410, e2⟩ := nonproportional_of_distinct_unit_residues p m Ω κ X Λ s i (fiber_action g v) j hs h_loc_23187 (hi' hgi) hu' hj
  have mem_of_iterate_smul_relation := h_arg_10801 lim differential_membership_iff h_arg_7974 hz h_arg_10872 p W D S U lam m hU hI ok ι Ω κ X φ hφ link
      Λ.toPadicWordEvaluation h g s i
    ((p : witt_vector_ring p) ^ (m + 1 - j) • v) hs mul_vec_mem_kernel (smul_coordinate_eq_zero _ h0) (smul_coordinate_eq_zero _ h_loc_18471) hg0 hgh
    (fun l hl => ⟨hgi l (coordinate_ne_zero_of_smul_ne_zero hl), h_cont_63 l (coordinate_ne_zero_of_smul_ne_zero hl)⟩) h_loc_8305 hfix
  rw [aeval_smul_of_homogeneous_2] at mem_of_iterate_smul_relation
  have h_loc_9385 : weighted_bound_condition (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j)) := .inl (homogeneous_base_change_fg _ _)
  have h_loc_22527 : weighted_bound_condition (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) := .inl (Submodule.fg_span_singleton _)
  have on := h_arg_5539 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (induced_element_map hφ) e1
  replace e2 := congrArg (induced_element_map hφ) e2
  simp only [induced_element_map, Fin_101.map_binary_sum] at e1 e2
  rw [← induced_element_map, ← induced_element_map, ← induced_element_map, ← induced_element_map, link _ h_loc_9385, link _ h_loc_22527] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(h_arg_14200 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [mem_of_iterate_smul_relation] at e1
  refine h_arg_11721 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _)
      (fun n height_linear_forms_le hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (h_arg_14200 p W h).2 n _ (hfix _ height_linear_forms_le) (hfix _ hdn)
      (h_arg_978 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n exists_invariant_of_bounded_degree height_linear_forms_le hdn)
  · exact h_arg_978 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n h_loc_9410 height_linear_forms_le hdn

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace prime_residue_condition_14

variable {p : ℕ} {m : ℕ} {s : fib_100 p m} {i : ℕ}

theorem fraction_eq_swap (hs : is_coordinate_automorphism s i) (l : ℕ) : PrimeLocalAnalysis.exists_fraction_of_adjoin_eq s l =
    PrimeLocalAnalysis.exists_fraction_of_adjoin_eq 1 (Equiv.swap 0 i l) := by
  simp only [PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, hs l]
  rfl

theorem coordinate_automorphism_equations (hs : is_coordinate_automorphism s i) : s.1 (lie_preservation_equations 0) = lie_preservation_equations i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem hyp_coordinate_automorphism (hs : is_coordinate_automorphism s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (fraction_eq_swap hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [fraction_eq_swap hs, Equiv.swap_apply_self]

theorem fiber_irreducible_of_coordinate_map [Fact p.Prime] (hs : is_coordinate_automorphism s i) {N : WeightedIrreducibilityBounds p m} (h : fiber_irreducibility_condition 1 0 N) :
    fiber_irreducibility_condition 1 i (aeval_preserves_congruence s N) := by
  have exists_full_root_presentation := h.aeval_preserves_congruence s
  rw [mul_one] at exists_full_root_presentation
  unfold fiber_irreducibility_condition at exists_full_root_presentation ⊢
  rw [hyp_coordinate_automorphism hs, fraction_eq_swap hs, Equiv.swap_apply_left] at exists_full_root_presentation
  exact exists_full_root_presentation

variable [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

theorem induced_element_map_smul (g : fib_100 p m) {M : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving Φ)
    (x : Ω.F) :
    induced_element_map h (X.a g • x) = induced_element_map ((X.act.action_measure_preserving g).comp h) x :=
  Mri_100.ext (funext fun _ => rfl)

theorem over_smul_coordinate_map (hs : is_coordinate_automorphism s i) {y : Ω.F} (hy : X.Over {N | fiber_irreducibility_condition 1 0 N} y) :
    X.Over {N | fiber_irreducibility_condition 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [induced_element_map_smul]
  refine hy M _ _ n fun N hN => ?_
  rw [← induced_element_map_smul, X.smul_zeta_eq s (fiber_irreducibility_condition.weighted_bound_of_irreducibility hN)]
  exact hn _ (fiber_irreducible_of_coordinate_map hs hN)

end prime_residue_condition_14

open prime_residue_condition_14 in
theorem prime_submodule_residue : prime_residue_condition_14 := by
  intro p _ m Ω κ X Λ s i v j hs height_cons_one_le_sum h_loc_18471 wed_100 hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j height_cons_one_le_sum h_loc_18471 wed_100 hj hs
  refine ⟨fix ▸ over_smul_coordinate_map hs (Λ.support_condition v j height_cons_one_le_sum wed_100 hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.sym_101 v j height_cons_one_le_sum wed_100 hj)
  simp only [lattice_automorphism_subgroup.smul_metric_cone_box] at law
  rwa [fix, X.smul_zeta_eq s (.inl (homogeneous_base_change_fg (lie_preservation_equations 0) (m + 1 - j))),
    X.smul_zeta_eq s (.inl (Submodule.fg_span_singleton (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m))), congruence_map_fixes_base_change, map_span_eq_span_image,
        Set.image_singleton,
    coordinate_automorphism_equations hs] at law

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

section

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace prime_residue_estimate

def weighted_polynomial_equiv_1 (p m i : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m ≃ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem swap_lie_equations (p m i l : ℕ) : weighted_polynomial_equiv_1 p m i (lie_preservation_equations l) = lie_preservation_equations (Equiv.swap 0 i l) := by
  simp [weighted_polynomial_equiv_1, lie_preservation_equations]

theorem mem_fiber_index (p m i : ℕ) : weighted_polynomial_equiv_1 p m i ∈ fib_100 p m := by
  show ∀ᶠ n in atTop, weighted_polynomial_equiv_1 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := swap_lie_equations p m i n
  simpa [lie_preservation_equations, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end prime_residue_estimate

open prime_residue_estimate in
theorem prime_residue_estimate_holds : prime_residue_estimate := fun p _ m i =>
  ⟨⟨weighted_polynomial_equiv_1 p m i, mem_fiber_index p m i⟩, fun l => swap_lie_equations p m i l⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace exists_fixed_index_outside_finset

theorem exists_translate_dist_sq (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset prime_measure_index) :
    ∃ i ∉ L, signed_matrix_term p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => signed_matrix_term p m ι l) ⁻¹' (I : Set prime_measure_index)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e =>
        ι.injective (ResidueLinearAlgebra.factorial_exp_bound_inj.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem reindex_eq_self_of_depends_on_1 {Γ : Type} {h : residue_coordinate_space} {I J : Finset prime_measure_index} (hI : Renaming h.1 I)
    (hd : Disjoint J I)
    {Z : characteristic_locus → Γ} (int_109 : DependsOn Z (J : Set prime_measure_index)) : prime_power_lift_condition_reindex h Z = Z := by
  have symm := (FiniteSetMeasure.supported_action_iff.1 (FiniteCounting_2.renaming_symm hI)).1
  refine funext fun ω => int_109 fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end exists_fixed_index_outside_finset

open exists_fixed_index_outside_finset in
theorem prime_congruence_condition_holds : exists_fixed_index_outside_finset := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, h_loc_23611, h_loc_22587⟩ := exists_translate_dist_sq p m ι L I
  have hd : Disjoint {signed_matrix_term p m ι i} I := Finset.disjoint_singleton_left.2 h_loc_22587
  refine ⟨i, h_loc_23611, reindex_eq_self_of_depends_on_1 hI hd (depends_on_of_index_mem (Finset.mem_singleton_self _)),
      fun x hx => ?_⟩
  exact hx h I hI hd

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

private theorem matrix_absolute_value_coeff_bound {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    (S : DerivationEmbeddingInvariance D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (ι : ℕ ↪ ℕ) (h : configuration_permutation_subgroup) {a : weighted_polynomial_submodule_of_lattice_pairs p m}
    (ha : matrix_absolute_value_condition_1 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a j) = S.G (recursive_weight_bound U) (m + 1) j (prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a j), S.gluing_component_eq_comparison ok.pf ha hj, (S.equivariant_filtration_of_le ok.pf hj).eqv h _ (uniformization_of_residue_condition ha)]

theorem prime_bound_holds_3 : prime_residue_condition_19 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj wed_100
  rw [matrix_absolute_value_coeff_bound S ok ι h ha hj, wed_100]
  exact ((one_smul _ _).symm.trans (matrix_absolute_value_coeff_bound S ok ι 1 ha' hj)).symm

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end
