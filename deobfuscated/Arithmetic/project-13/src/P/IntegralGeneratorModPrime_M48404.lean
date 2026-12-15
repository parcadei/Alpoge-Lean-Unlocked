import P.AssemblePadicTermsAppend_M84916
import P.ExistsRescaledParameterBounds_M35835

section

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace word_point_eq_of_residue_preorder

theorem submodule_preorder_trans {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : prime_residue_space_3 p} (huv : u.SubmodulePreorder n v)
    (hvw : v.SubmodulePreorder n w) : u.SubmodulePreorder n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end word_point_eq_of_residue_preorder

theorem prime_set_bound_holds : word_point_eq_of_residue_preorder := by
  intro h_loc_23776 h_arg_3048 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := h_arg_3048 p m w hw
  exact (h_loc_23776 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (word_point_eq_of_residue_preorder.submodule_preorder_trans huw hc))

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

namespace local_prime_condition_of_gluing
variable {p m : ℕ}

theorem eq_zero_of_smul_eq_zero_2 {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) :
    c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • lie_preservation_equations 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem linearized_chart_inf_gluing_eq_bot {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : a 0 = 0) (j : ℕ) : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) ⊓ homogeneous_gluing_base_change a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem gluing_base_change_complement {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : a 0 = 0) (ha : matrix_absolute_value_condition_1 a) {j : ℕ} (hj : j ≤ m + 1) :
    map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) = homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, PrimeResidue_1.generator_pow_prime_pow_eq_zero le_rfl, zero_smul]
  rw [homogeneous_gluing_base_change, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) ⊓ homogeneous_gluing_base_change a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [linearized_chart_inf_gluing_eq_bot h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := eq_zero_of_smul_eq_zero_2 ha hcb
    rw [mul_comm, ← PrimeResidue_1.prime_pow_dvd_iff_zero, PrimeResidue_1.prime_pow_dvd_mul_iff le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j)
        (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem assembled_pow_smul_mem (a : weighted_polynomial_submodule_of_lattice_pairs p m) (k : ℕ) :
    (assemble_polynomial_family ((p : ZMod (p ^ (m + 1))) ^ k • a)).SubmodulePreorder (m + 1) ((p : witt_vector_ring p) ^ k • assemble_polynomial_family a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : witt_vector_ring p) = ((p ^ (m + 1) : ℕ) : witt_vector_ring p) * (n / p ^ (m + 1) : ℕ) +
      (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : witt_vector_ring p) ^ k * ((a l).val : witt_vector_ring p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : witt_vector_ring p), ?_⟩
  simp only [assemble_polynomial_family, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast,
      ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

theorem phase_action_on_generators {b : weighted_polynomial_submodule_of_lattice_pairs p m} (hb : b 0 = 0) (D : ℕ) :
    X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D [(b, 1)]) = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b)) := by
  have h1 : Units.mk0 (1 : padic_matrix_set_transform p) one_ne_zero = 1 := Units.ext rfl
  have hr : pam_100 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (padic_matrix_set_transform p) p D).symm
  simp only [transform_weighted_pairs, List.map_cons, List.map_nil, hr, EquivariantPrimeFamily.exists_uniform_valuation_bound_of_is_algebraic, EquivariantPrimeFamily.exists_simultaneous_valuation_decomposition, List.prod_cons,
      List.prod_nil, mul_one]
  rw [EquivariantPrimeFamily.recursive_weight_bound, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.smul_zeta_eq _ (Or.inl (Submodule.fg_span_singleton _)), linearized_chart_equivariant, transvection_apply_1, Finsupp.single_eq_same,
        one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem integral_generator_mod_prime (hL : prime_measure_square_corner_bounds) (O : PadicWordEvaluation X) {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : witt_vector_ring p) ^ k • assemble_polynomial_family a) = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with noe_100
  have hb : b 0 = 0 := by simp [noe_100, h0]
  have hw : (assemble_padic_terms [(b, (1 : padic_matrix_set_transform p))]).SubmodulePreorder (m + 1) ((p : witt_vector_ring p) ^ k • assemble_polynomial_family a) := by
    simpa [assemble_padic_terms] using assembled_pow_smul_mem a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : filtration_converges_at_prime p (fun D => X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D [(b, 1)])) (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [phase_action_on_generators hb]; exact SquareCornerBounds.exists_root_reflection_matrix _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end local_prime_condition_of_gluing

open local_prime_condition_of_gluing in
theorem finite_prime_bound_holds_1 : local_prime_condition_of_gluing := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with noe_100
  have fg : ∀ v : weighted_polynomial_submodule_of_lattice_pairs p m, weighted_bound_condition (map_aeval_eq_zero_of_ker_le v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j) ≤ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have disjoint_span_image_1 := linearized_chart_inf_gluing_eq_bot h0 j
  refine ⟨EquivariantPrimeFamily.Over.zeta (X := X) (show fiber_irreducibility_condition 1 0 (homogeneous_gluing_base_change a j) from Or.inl
      ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff_1.2 (by simp [h0]))
  have hLE : homogeneous_gluing_base_change a j ⊓ homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (disjoint_span_image_1 ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : homogeneous_gluing_base_change a j ⊔ homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j) ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) = map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b) ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self (lie_preservation_equations 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) :
          (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b) ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (homogeneous_gluing_base_change a j ⊔ homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j)) ⊓ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) =
      homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, disjoint_span_image_1, sup_bot_eq]
  rw [X.exists_bihomogeneous_coordinates.mod (homogeneous_gluing_base_change a j) (homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j)) (fg _) (fg _), hLE, X.exists_bihomogeneous_coordinates.bot, box_zero_eq_top,
    X.exists_bihomogeneous_coordinates.mod (homogeneous_gluing_base_change a j ⊔ homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j)) (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m))
        (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    integral_generator_mod_prime hL O h0, X.exists_bihomogeneous_coordinates.mod (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b)) (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) (fg _) (fg _), hsup, hinf,
        gluing_base_change_complement h0 ha hj]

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

namespace prime_subset_condition

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem fiber_action_smul (g : fib_100 p m) (c : witt_vector_ring p) (v : prime_residue_space_3 p) : fiber_action g (c • v) =
    c • fiber_action g v := by
  unfold fiber_action
  rw [Finsupp.sum_smul_index (h := fun l x => x • assemble_polynomial_family (g.1 (lie_preservation_equations l))) fun _ => zero_smul _ _,
      Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem zero_lie_base_change_invariant (g : fib_100 p m) (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (k : ℕ) : aeval_preserves_congruence g (homogeneous_gluing_base_change (lie_preservation_equations 0) k) =
    homogeneous_gluing_base_change (lie_preservation_equations 0) k := by
  rw [congruence_map_fixes_base_change, hg]

theorem zero_lie_chart_invariant (g : fib_100 p m) (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) : aeval_preserves_congruence g (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) = map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) := by
  rw [map_aeval_eq_zero_of_ker_le, map_span_eq_span_image, Set.image_singleton, hg]

theorem fiber_irreducibility_preserved {g : fib_100 p m} (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (hh : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) {N : WeightedIrreducibilityBounds p m}
    (h : fiber_irreducibility_condition 1 0 N) : fiber_irreducibility_condition 1 0 (aeval_preserves_congruence g N) := by
  have exists_full_root_presentation := h.aeval_preserves_congruence g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← congruence_hyp, hh]
  unfold fiber_irreducibility_condition at exists_full_root_presentation ⊢
  rw [hyp_eq] at exists_full_root_presentation
  simp only [PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, mul_one, hg] at exists_full_root_presentation
  exact exists_full_root_presentation

variable {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

theorem induced_element_map_smul (g : fib_100 p m) {M : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving Φ)
    (x : Ω.F) :
    induced_element_map h (X.a g • x) = induced_element_map ((X.act.action_measure_preserving g).comp h) x :=
  Mri_100.ext (funext fun _ => rfl)

theorem action_preserves_irreducible_locus {g : fib_100 p m} (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (hh : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | fiber_irreducibility_condition 1 0 N} y) : X.Over {N | fiber_irreducibility_condition 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [induced_element_map_smul]
  refine hy M _ _ n fun N hN => ?_
  rw [← induced_element_map_smul, X.smul_zeta_eq g (fiber_irreducibility_condition.weighted_bound_of_irreducibility hN)]
  exact hn _ (fiber_irreducibility_preserved hg hh hN)

end prime_subset_condition

open prime_subset_condition in
theorem prime_subset_condition_holds : prime_subset_condition := by
  intro p _ m Ω κ X O g v j y wed_100 hg hh hy
  obtain ⟨support_condition, law⟩ := hy
  refine ⟨action_preserves_irreducible_locus hg hh support_condition, ?_⟩
  have off : ((p : witt_vector_ring p) ^ (m + 1 - j) • v) 0 = 0 := by
    rw [Finsupp.smul_apply, wed_100, _root_.smul_zero]
  have homogeneous_frobenius_lift := X.smul_zeta_eq g (.inl (homogeneous_base_change_fg (lie_preservation_equations 0) (m + 1 - j)))
  have bounded_complexity_polynomial_locus := X.smul_zeta_eq g (.inl (Submodule.fg_span_singleton (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)))
  rw [zero_lie_base_change_invariant g hg] at homogeneous_frobenius_lift
  rw [zero_lie_chart_invariant g hg] at bounded_complexity_polynomial_locus
  rw [← fiber_action_smul, ← O.move g _ off hg hh, ← homogeneous_frobenius_lift, ← bounded_complexity_polynomial_locus, ← lattice_automorphism_subgroup.smul_metric_cone_box, ← lattice_automorphism_subgroup.smul_metric_cone_box,
      ← lattice_automorphism_subgroup.smul_metric_cone_box, law]

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

section

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

private theorem update_mul_smul_eq_smul_update (c s : witt_vector_ring p) (v : prime_residue_space_3 p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem weighted_condition_of_fg {a : ℕ} (ha : a ≠ 0) {N : WeightedIrreducibilityBounds p m} (hN : N.FG) (h : N ≤ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) :
    (X.padic_value_prime_zpow a).weighted_witt_matrix_condition (X.ζ N) := by
  have exists_homogeneous_substitution := PrimeIdealTheory_1.integer_weight_single (N := N) (N' := ⊥) (a := a)
    (h.trans (PrimeIdealTheory_1.other_chart_le_hyperplane 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at exists_homogeneous_substitution
  exact X.weighted_matrix_condition_of_integer_weight (.inl hN) exists_homogeneous_substitution

private theorem torsion_unit_action {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (padic_matrix_set_transform p)ˣ) {y : Ω.F}
    (hy : X.Over {N | fiber_irreducibility_condition 1 0 N} y) :
    X.Over {N | fiber_irreducibility_condition 1 0 N} (unit_action_hom ((X.padic_value_prime_zpow a).tor p D r) • y) := by
  refine EquivariantPrimeFamily.Over.exists_adjoin_coeffs_of_valuation_cover ?_ hy
  rw [Sig_100.tor_fst]
  refine EquivariantPrimeFamily.admissible_valuation_transfer.fif_100 ?_ ?_ _
  · rw [X.padic_value_prime_zpow_up]
    exact EquivariantPrimeFamily.Over.zeta (PrimeIdealTheory_1.fiber_irreducibility_pair ha).1
  · rw [X.prime_power_component_eq_zeta]
    exact EquivariantPrimeFamily.Over.zeta (PrimeIdealTheory_1.fiber_irreducibility_pair ha).2

theorem prime_submodule_criterion_2 : finite_prime_condition_19 := by
  intro lim cancel h_arg_1782 p _ m Ω κ X O a t v j y ha height_cons_one_le_sum hj ⟨hy, orbit_height⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have h_loc_23122 : ∀ D, unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j)) =
      X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j)) := fun D =>
    ResidueCoordinateRatios.torus_unit_fixes (weighted_condition_of_fg ha (homogeneous_base_change_fg _ _) (PrimeIdealTheory_1.gluing_le_chart _ _)) D _
  have weighted_trace_comparison : ∀ D, unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) :=
      fun D =>
    ResidueCoordinateRatios.torus_unit_fixes (weighted_condition_of_fg ha (Submodule.fg_span_singleton _) le_rfl) D _
  have exists_full_root_presentation : ∀ D, (unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) ⊞₂
      X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) =
      unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • O.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v) ⊞₂ X.ζ
          (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := by
    intro D
    calc _ = unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) •
          ((y ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) := by
          rw [lattice_automorphism_subgroup.smul_metric_cone_box, lattice_automorphism_subgroup.smul_metric_cone_box, h_loc_23122, weighted_trace_comparison]
      _ = _ := by rw [orbit_height, lattice_automorphism_subgroup.smul_metric_cone_box, weighted_trace_comparison]
  have h0 : ((p : witt_vector_ring p) ^ (m + 1 - j) • v) 0 = 0 := by simp [height_cons_one_le_sum]
  obtain ⟨c, hc⟩ := O.witt_transform_of_linear_independent a t _ ha h0
  rw [update_mul_smul_eq_smul_update] at hc
  have tendsto_abs_eval_sub : ∀ᶠ D in atTop, SquareCornerBounds ((unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y ⊞₂ X.ζ
      (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) ⊞₂
      X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) (O.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v.update a
          (WittVector.teichmuller p (t : padic_matrix_set_transform p) * v a)) ⊞₂
      X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [exists_full_root_presentation]
    refine (hD.box (SquareCornerBounds.exists_root_reflection_matrix _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, h_loc_8654⟩ := eventually_atTop.1 tendsto_abs_eval_sub
  have analytic_bound_half_ball : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
      SquareCornerBounds (unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y)
      (unit_action_hom ((X.padic_value_prime_zpow a).tor p D' (transform_padic_unit D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (torsion_unit_action ha D _ hy) (torsion_unit_action ha D' _ hy) ?_
    refine ((h_loc_8654 D hD).trans (h_loc_8654 D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 analytic_bound_half_ball
  refine ⟨y', ⟨h_arg_1782 p m Ω κ X _ _ y' (fun D => torsion_unit_action ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, tendsto_abs_eval_sub⟩
  simpa using (hD.box (SquareCornerBounds.exists_root_reflection_matrix (X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) le_rfl)).box
      (SquareCornerBounds.exists_root_reflection_matrix (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) le_rfl)

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace coordinate_automorphism_fixes_glued_point

variable {p m : ℕ}

theorem coordinate_automorphism_fixes_of_zero {g : fib_100 p m} {i : ℕ} {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : a 0 = 0) (hi : a i = 0)
    (hg : is_coordinate_automorphism g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hlo_200 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • lie_preservation_equations (p := p) (j := m) l := by simp [lie_preservation_equations]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hlo_200 hli]

theorem congruence_map_fixes_base_change {g : fib_100 p m} {i : ℕ} {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : is_coordinate_automorphism g i)
    (j : ℕ) :
    aeval_preserves_congruence g (homogeneous_gluing_base_change a j) = homogeneous_gluing_base_change a j := by
  rw [aeval_preserves_congruence, homogeneous_gluing_base_change, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      coordinate_automorphism_fixes_of_zero h0 hi hg]

end coordinate_automorphism_fixes_glued_point

theorem finite_prime_bound_holds : coordinate_automorphism_fixes_glued_point := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.smul_zeta_eq g (Or.inl (homogeneous_base_change_fg a j)), coordinate_automorphism_fixes_glued_point.congruence_map_fixes_base_change h0 hi hg]

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

variable {p m : ℕ}

private lemma basis_mem_hyp_of_ne {k l : ℕ} (exists_compatible_local_transform : k ≠ l) : (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ hyp (1 : fib_100 p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 exists_compatible_local_transform, rfl⟩

private lemma apply_eq_zero_of_mem_hyp {l : ℕ} {x : weighted_polynomial_submodule_of_lattice_pairs p m} (hx : x ∈ hyp (1 : fib_100 p m) l) :
    x l = 0 := by
  have hle : hyp (1 : fib_100 p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have exists_compatible_local_transform : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [Ari_102.PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, lie_preservation_equations, exists_compatible_local_transform]
  simpa using hle hx

private lemma coordinate_swap_single {s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) (k : ℕ)
    (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : weighted_polynomial_submodule_of_lattice_pairs p m) = c • lie_preservation_equations k := by simp [lie_preservation_equations]
  rw [hk, map_smul, hs k]
  simp [lie_preservation_equations]

private lemma coordinate_swap_eq_self_of_zero {s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) {x : weighted_polynomial_submodule_of_lattice_pairs p m}
    (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have matrix_comparison_of_local_data : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [coordinate_swap_single hs, Equiv.swap_apply_of_ne_of_ne matrix_comparison_of_local_data hki]

private lemma coordinate_swap_commutes_of_fixed {g s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) (hg0 : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0)
    (hgi : g.1 (lie_preservation_equations i) = lie_preservation_equations i) (log_height_linear_family : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) (hhi : aeval_preserves_congruence g (hyp 1 i) = hyp 1 i)
    (k : ℕ) :
    s.1 (g.1 (lie_preservation_equations k)) = g.1 (s.1 (lie_preservation_equations k)) := by
  by_cases matrix_comparison_of_local_data : k = 0
  · subst matrix_comparison_of_local_data
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have h_mem_2540 : g.1 (lie_preservation_equations k) ∈ hyp (1 : fib_100 p m) 0 := by
    rw [← log_height_linear_family]; exact Submodule.mem_map_of_mem (basis_mem_hyp_of_ne matrix_comparison_of_local_data)
  have h_mem_906 : g.1 (lie_preservation_equations k) ∈ hyp (1 : fib_100 p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (basis_mem_hyp_of_ne hki)
  rw [coordinate_swap_eq_self_of_zero hs (apply_eq_zero_of_mem_hyp h_mem_2540)
      (apply_eq_zero_of_mem_hyp h_mem_906), hs k,
    Equiv.swap_apply_of_ne_of_ne matrix_comparison_of_local_data hki]

theorem prime_power_submodule_criterion : prime_set_bound := by
  intro p _ m g s i hs hg0 hgi log_height_linear_family hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : weighted_polynomial_submodule_of_lattice_pairs p m) = c • lie_preservation_equations k := by simp [lie_preservation_equations]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [coordinate_swap_commutes_of_fixed hs hg0 hgi log_height_linear_family hhi k]

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end
