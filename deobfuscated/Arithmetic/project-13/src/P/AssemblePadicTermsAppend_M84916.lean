import P.SubmodulePreorder_M60356
import P.MatrixBoundsOfEntrywiseApprox_M33362

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

def local_prime_condition_3 (O : PadicWordEvaluation X) (v : prime_residue_space_3 p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | fiber_irreducibility_condition 1 0 N} y ∧
    (y ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) =
        O.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))

def is_coordinate_automorphism (g : fib_100 p m) (i : ℕ) : Prop := ∀ l, g.1 (lie_preservation_equations l) = lie_preservation_equations (Equiv.swap 0 i l)

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

def prime_finset_condition_5 : Prop := ∀ (L : Type) [CompleteValuedLattice L] (x y : Mri_100 L), SquareCornerBounds x y 0 → x = y

def square_corner_estimate_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ)
    (X : EquivariantPrimeFamily m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | fiber_irreducibility_condition 1 0 N} x → X.Over {N | fiber_irreducibility_condition 1 0 N} y →
  SquareCornerBounds ((x ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) k)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)))
      ((y ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) k)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) c → SquareCornerBounds x y c

def finite_prime_bound_finset_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ)
    (X : EquivariantPrimeFamily m Ω κ) (𝒩 : Set (WeightedIrreducibilityBounds p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → filtration_converges_at_prime p x y → X.Over 𝒩 y

def prime_family_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : prime_residue_space_3 p), w 0 = 0 →
  ∃ u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p), (∀ l ∈ u, l.1 0 = 0) ∧ (assemble_padic_terms u).SubmodulePreorder (m + 1) w

def word_point_eq_of_residue_preorder : Prop := prime_measure_square_corner_bounds → prime_family_condition_4 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (O : PadicWordEvaluation X) (w w' : prime_residue_space_3 p),
  w 0 = 0 → w' 0 = 0 → w.SubmodulePreorder (m + 1) w' → O.pt w = O.pt w'

def local_prime_condition_of_gluing : Prop := prime_measure_square_corner_bounds → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ)
    (X : EquivariantPrimeFamily m Ω κ) (O : PadicWordEvaluation X) (a : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ),
  a 0 = 0 → matrix_absolute_value_condition_1 a → j ≤ m + 1 → local_prime_condition_3 O (assemble_polynomial_family a) j (X.ζ (homogeneous_gluing_base_change a j))

def prime_subset_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ)
    (X : EquivariantPrimeFamily m Ω κ) (O : PadicWordEvaluation X) (g : fib_100 p m) (v : prime_residue_space_3 p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 → local_prime_condition_3 O v j y →
      local_prime_condition_3 O (fiber_action g v) j (X.a g • y)

def finite_prime_condition_19 : Prop := prime_measure_square_corner_bounds → square_corner_estimate_1 → finite_prime_bound_finset_condition → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (O : PadicWordEvaluation X) (a : ℕ) (t : (padic_matrix_set_transform p)ˣ)
  (v : prime_residue_space_3 p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → local_prime_condition_3 O v j y →
  ∃ y', local_prime_condition_3 O (v.update a (WittVector.teichmuller p (t : padic_matrix_set_transform p) * v a)) j y' ∧
    filtration_converges_at_prime p (fun D => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y) y'

def coordinate_automorphism_fixes_glued_point : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ)
    (X : EquivariantPrimeFamily m Ω κ) (g : fib_100 p m) (i : ℕ) (a : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ),
  a 0 = 0 → a i = 0 → is_coordinate_automorphism g i → X.a g • X.ζ (homogeneous_gluing_base_change a j) = X.ζ (homogeneous_gluing_base_change a j)

def prime_set_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : fib_100 p m) (i : ℕ), is_coordinate_automorphism s i →
    g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 →
  g.1 (lie_preservation_equations i) = lie_preservation_equations i → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 → aeval_preserves_congruence g (hyp 1 i) = hyp 1 i → s * g = g * s

def transformed_unit_action_fixed_point_condition : Prop := prime_measure_square_corner_bounds → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ)
    (X : EquivariantPrimeFamily m Ω κ) (s : fib_100 p m) (i a : ℕ) (t : (padic_matrix_set_transform p)ˣ) (y y' : Ω.F),
  is_coordinate_automorphism s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  filtration_converges_at_prime p (fun D => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y) y' → X.a s • y' = y'

def mem_of_admissible_residue_vanishing : Prop := submodule_residue_condition → prime_residue_condition_4 →
    ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (prime_residue_space_3 p)),
  (∀ a : weighted_polynomial_submodule_of_lattice_pairs p m, matrix_absolute_value_condition_1 a → (∀ f ∈ F, a f = 0) → assemble_polynomial_family a ∈ C) →
  (∀ v v' : prime_residue_space_3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.SubmodulePreorder (m + 1) v' →
      v' ∈ C) →
  (∀ (g : fib_100 p m) (v : prime_residue_space_3 p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (lie_preservation_equations f) = lie_preservation_equations f ∧ aeval_preserves_congruence g (hyp 1 f) = hyp 1 f) → fiber_action g v ∈ C) →
  (∀ (a : ℕ) (t : (padic_matrix_set_transform p)ˣ) (v : prime_residue_space_3 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : padic_matrix_set_transform p) * v a) ∈ C) →
  ∀ v : prime_residue_space_3 p, v.admissible_residue → (∀ f ∈ F, v f = 0) → v ∈ C

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

def prime_list_of_finset : Prop := exists_teichmuller_expansion_mod_pow → prime_family_condition_4

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem smul_apply_eq_zero {v : prime_residue_space_3 p} {l : ℕ} (c : witt_vector_ring p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem submodule_preorder_smul {v v' : prime_residue_space_3 p} {n : ℕ} (c : witt_vector_ring p) (h : v.SubmodulePreorder n v') :
    (c • v).SubmodulePreorder n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem apply_succ_sup_support (v : prime_residue_space_3 p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem prime_bound_of_digit_estimates (digits : exists_teichmuller_expansion_mod_pow) (zero : prime_finset_condition_5) (cancel : square_corner_estimate_1)
    (h_arg_6319 : finite_prime_bound_finset_condition)
    (differential_membership_iff : prime_list_of_finset) (exists_extension_of_basis_agreement : word_point_eq_of_residue_preorder) (base : local_prime_condition_of_gluing) (move : prime_subset_condition) (witt_transform_of_linear_independent : finite_prime_condition_19)
    (canonical_height_reduction_1 : coordinate_automorphism_fixes_glued_point) (h_arg_6108 : prime_set_bound) (profile_scale : transformed_unit_action_fixed_point_condition) (reachable_vertex_lift : mem_of_admissible_residue_vanishing) :
        congruence_lines_of_padic_word_evaluation := by
  intro lim weighted_idempotent_presentation trace_mul_nilpotent_eq_zero p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', local_prime_condition_3 O v j y → local_prime_condition_3 O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact SquareCornerBounds.exists_root_reflection_matrix _ le_rfl))
  let line : prime_residue_space_3 p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (local_prime_condition_3 O v j)
  have shear_eq_update : ∀ {v j y}, local_prime_condition_3 O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (local_prime_condition_3 O v j) ⟨y, hy⟩) hy
  have h_loc_1258 : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.SubmodulePreorder (m + 1) v' →
      O.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v) = O.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v') :=
          fun v v' j h0 h_loc_23187 hc =>
    exists_extension_of_basis_agreement lim (differential_membership_iff digits) p m Ω κ X O _ _ (smul_apply_eq_zero _ h0) (smul_apply_eq_zero _ h_loc_23187)
            (submodule_preorder_smul _ hc)
  let C : ℕ → Set (prime_residue_space_3 p) := fun i =>
      {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, local_prime_condition_3 O v j y ∧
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
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (h_loc_12629 0 fixed_subfield) (hg 0 fixed_subfield).1 (hg 0 fixed_subfield).2 hy,
          fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, h_arg_6108 p m g s i hs' (hg 0 fixed_subfield).1 (hg i coordinate_expansion_condition).1 (hg 0 fixed_subfield).2 (hg i coordinate_expansion_condition).2,
          map_mul,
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
    obtain ⟨y', hy', ht⟩ := witt_transform_of_linear_independent lim cancel h_arg_6319 p m Ω κ X O a t v j _ ha h0 hj
        (good v j h0 hu hj)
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

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101

theorem prime_finset_condition_holds_4 : prime_finset_condition_5 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace square_corner_estimate_1

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

theorem integer_weight_of_fiber_irreducibility {N : WeightedIrreducibilityBounds p m} (h : fiber_irreducibility_condition 1 0 N) : finsupp_integer_weight_compatibility (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using PrimeIdealTheory_1.integer_weight_single (N' := ⊥) le bot_le 1
  · have line : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line,
          (PrimeIdealTheory_1.linearized_chart_is_compl (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact PrimeIdealTheory_1.integer_weight_single inf_le_left le_rfl 1

theorem weighted_matrix_at_zero {x : Ω.F} (hx : X.Over {N | fiber_irreducibility_condition 1 0 N} x) : (X.padic_value_prime_zpow 0).weighted_witt_matrix_condition x := by
  have the_104 := hx Ω (int_102.Hom.analytic_at_matrix_of Ω.toint_102) (Fin_101.is_measure_preserving.analytic_at_matrix_of Ω) (X.padic_value_prime_zpow 0) fun N hN =>
    X.weighted_matrix_condition_of_integer_weight hN.weighted_bound_of_irreducibility (integer_weight_of_fiber_irreducibility hN)
  have sta_101 : induced_element_map (Fin_101.is_measure_preserving.analytic_at_matrix_of Ω) x = x := Mri_100.ext rfl
  rwa [sta_101] at the_104

theorem weighted_matrix_gluing (k : ℕ) : (X.padic_value_prime_zpow 0).weighted_witt_matrix_condition (X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) k)) := by
  have exists_homogeneous_substitution := PrimeIdealTheory_1.integer_weight_single (p := p) (m := m) (N := ⊥) bot_le
      (PrimeIdealTheory_1.gluing_le_chart (lie_preservation_equations 0) k) 1
  rw [bot_sup_eq] at exists_homogeneous_substitution
  exact X.weighted_matrix_condition_of_integer_weight (.inl (homogeneous_base_change_fg _ _)) exists_homogeneous_substitution

end square_corner_estimate_1

open square_corner_estimate_1 in
theorem square_corner_bound : square_corner_estimate_1 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : Mri_100.compatible_ring_filtrations (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) (X.padic_value_prime_zpow 0).exi_145 := X.padic_value_prime_zpow_up 0 ▸ (X.padic_value_prime_zpow 0).adj_100
  have scale_eq_2 := (X.padic_value_prime_zpow 0).adj_100.weighted_matrix_condition_add_2 (weighted_matrix_at_zero hx) (weighted_matrix_gluing k)
  have parameter_eq_3 := (X.padic_value_prime_zpow 0).adj_100.weighted_matrix_condition_add_2 (weighted_matrix_at_zero hy) (weighted_matrix_gluing k)
  rw [X.padic_value_prime_zpow_up 0] at scale_eq_2 parameter_eq_3
  have mab_100 := h.presentation_support_restriction hz scale_eq_2 parameter_eq_3
  have sup : (⊥ : WeightedIrreducibilityBounds p m) ⊔ homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq 1 0) k = homogeneous_gluing_base_change (lie_preservation_equations 0) k := bot_sup_eq _
  rw [← sup] at mab_100
  have h_loc_23192 := EquivariantPrimeFamily.square_corner_bounds_translate (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy mab_100
  simpa [X.exists_bihomogeneous_coordinates.bot, box_zero_eq_top] using h_loc_23192

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

section

open Filter Topology
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101 w_arith.AllDegreesForm_1

variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem filtration_pair_compatible_iinf (n : Sig_100 M) {ι : Type} (S : ι → M.Sub Unit)
    (h : ∀ i, n.filtration_pair_compatible_1 (S i)) :
    n.filtration_pair_compatible_1 (⨅ i, S i) := by
  obtain ⟨C, -, -, the_104⟩ := n.exists_cell_measure_of_steps
  refine (the_104 _).1 (com_127 fun E _ => ?_)
  refine le_iInf fun i => (int_102.Sub.transform_submodule_mono _ (iInf_le S i)).trans ?_
  exact tra_127 ((the_104 (S i)).2 (h i)) _

private theorem step_eq_iinf_shift {L : Type} [CompleteValuedLattice L] (z : ℕ → Mri_100 L) (w : Mri_100 L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (mab_100 : ∀ D, SquareCornerBounds (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (mab_100 D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((mab_100 D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem weighted_matrix_condition_of_limit {p : ℕ} (hp : 1 < p) (n : Sig_100 M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.weighted_witt_matrix_condition (z D)) (lim : filtration_converges_at_prime p z w) : n.weighted_witt_matrix_condition w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, h_loc_8654⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp
        (tendsto_add_atTop_nat D₀))
  have mab_100 : ∀ D, SquareCornerBounds (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (h_loc_8654 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [step_eq_iinf_shift (fun D => z (D + D₀)) w _ he mab_100 a]
  exact filtration_pair_compatible_iinf n _ fun D => hz (D + D₀) _

theorem prime_finset_condition_holds_5 : finite_prime_bound_finset_condition := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact weighted_matrix_condition_of_limit (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (square_corner_bounds_map_iff h).2 hD⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs lie_preservation_equations)

namespace prime_list_of_finset

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem assemble_padic_terms_append (u v : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : assemble_padic_terms (u ++ v) = assemble_padic_terms u + assemble_padic_terms v := by
  simp [assemble_padic_terms, List.map_append, List.sum_append]

theorem assemble_padic_terms_flat_map {ι : Type} (L : List ι) (f : ι → List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    assemble_padic_terms (L.flatMap f) = (L.map fun i => assemble_padic_terms (f i)).sum := by
  induction L with
  | nil => simp [assemble_padic_terms]
  | cons a L ih => simp [List.flatMap_cons, assemble_padic_terms_append, ih]

theorem witt_single_prime_power (l c : ℕ) (hc : c < m + 1) :
    assemble_polynomial_family (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : weighted_polynomial_submodule_of_lattice_pairs p m) =
        Finsupp.single l ((p : witt_vector_ring p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold assemble_polynomial_family
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def weighted_polynomial_pairs_1 (l : ℕ) (t : ℕ → padic_matrix_set_transform p) (n : ℕ) : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem assemble_weighted_pairs_of_le_succ (l : ℕ) (t : ℕ → padic_matrix_set_transform p) (n : ℕ) (hn : n ≤ m + 1) :
    assemble_padic_terms (weighted_polynomial_pairs_1 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n,
          (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [weighted_polynomial_pairs_1, assemble_padic_terms]
  | succ n ih =>
    have hlast := witt_single_prime_power (p := p) (m := m) l n (by omega)
    rw [weighted_polynomial_pairs_1, List.range_succ, List.map_append, assemble_padic_terms_append, ← weighted_polynomial_pairs_1, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [assemble_padic_terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end prime_list_of_finset

open prime_list_of_finset in
theorem prime_list_of_finset_holds : prime_list_of_finset := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => weighted_polynomial_pairs_1 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, weighted_polynomial_pairs_1,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hlo_200 : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hlo_200]
  · intro l
    rw [assemble_padic_terms_flat_map, Finset.sum_map_toList w.support fun i =>
        assemble_padic_terms (weighted_polynomial_pairs_1 (m := m) i (t i) (m + 1))]
    simp only [assemble_weighted_pairs_of_le_succ _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end
