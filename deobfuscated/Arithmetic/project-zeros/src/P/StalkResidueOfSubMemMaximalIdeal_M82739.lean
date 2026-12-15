module

public import P.SubmodulePreorder_M44948
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.PairedIntegralsEqDiagonal_M19709
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.RecursiveWeightBoundZero_M39982
public import P.ExistsUniformValuationBoundOfIsAlgebra_M30984
public import P.ContDiffAtSmulFderivApply_M61821
public import P.ExistsIndepUniformSplit_M62030

@[expose] public section

open Filter
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102 Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace prime_residue_condition_58
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
theorem preserves_zero_coordinate {g : fib_100 p m} (hH : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) {v : weighted_polynomial_submodule_of_lattice_pairs p m} (wed_100 : v 0 = 0) : g.1 v 0 = 0 :=
  mem_hyp_one_iff_1.1 (hH.le (Submodule.mem_map_of_mem (mem_hyp_one_iff_1.2 wed_100)))

omit [Fact p.Prime] in
theorem stalk_residue_of_sub_mem_maximal_ideal {g : fib_100 p m} (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : g.1 v = v 0 • lie_preservation_equations 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem mul_update_index_pair {g : fib_100 p m} (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (hH : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) (u : weighted_polynomial_submodule_of_lattice_pairs p m) :
    g * update_index_pair 0 u = update_index_pair 0 (g.1 u) * g := by
  have off : ∀ v : weighted_polynomial_submodule_of_lattice_pairs p m, g.1 (v.erase 0) 0 = 0 := fun v => preserves_zero_coordinate hH Finsupp.erase_same
  have zero : ∀ v : weighted_polynomial_submodule_of_lattice_pairs p m, g.1 v 0 = v 0 := fun v => by
    rw [stalk_residue_of_sub_mem_maximal_ideal hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [stalk_residue_of_sub_mem_maximal_ideal hg u, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((update_index_pair 0 u).1 v) = (update_index_pair 0 (g.1 u)).1 (g.1 v)
  rw [transvection_apply_1, transvection_apply_1, map_add, map_smul, zero, erase]

section Action
variable {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {g : fib_100 p m}

theorem recursive_weight_bound_equivariant (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (hH : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : padic_matrix_set_transform p) :
    X.a g * X.recursive_weight_bound 0 u D t = X.recursive_weight_bound 0 (g.1 u) D t * X.a g := by
  have fix : X.translate_level_set g (X.padic_value_prime_zpow 0) = X.padic_value_prime_zpow 0 := by
    rw [← X.transport_zero, X.translate_transport_eq hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (padic_matrix_set_transform p)ˣ, X.a g * unit_action_hom ((X.padic_value_prime_zpow 0).tor p D s) = unit_action_hom ((X.padic_value_prime_zpow 0).tor p D s) * X.a g :=
    fun s => by rw [X.torsion_action_translate, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.recursive_weight_bound_zero, X.recursive_weight_bound_zero, mul_one, one_mul]
  · simp only [EquivariantPrimeFamily.recursive_weight_bound, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (update_index_pair 0 u)), ← map_mul, mul_update_index_pair hg hH,
      map_mul, mul_assoc, comm]

theorem valuation_decomposition_equivariant (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (hH : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) (D : ℕ) :
    X.a g * X.exists_simultaneous_valuation_decomposition D u = X.exists_simultaneous_valuation_decomposition D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [EquivariantPrimeFamily.exists_simultaneous_valuation_decomposition]
  | cons x u ih =>
    simp only [EquivariantPrimeFamily.exists_simultaneous_valuation_decomposition, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, recursive_weight_bound_equivariant X hg hH, mul_assoc, ih, mul_assoc]

theorem span_power_bound_invariant (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (hH : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) (D : ℕ) :
    X.a g • X.exists_uniform_valuation_bound_of_is_algebraic D u = X.exists_uniform_valuation_bound_of_is_algebraic D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [EquivariantPrimeFamily.exists_uniform_valuation_bound_of_is_algebraic, EquivariantPrimeFamily.exists_uniform_valuation_bound_of_is_algebraic, ← mul_smul, valuation_decomposition_equivariant X hg hH, mul_smul, X.smul_zeta_eq g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [aeval_preserves_congruence, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def translate_weighted_pairs (a : ℕ) (t : padic_matrix_set_transform p) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) :=
  u.flatMap fun x => [(x.1 - x.1 a • lie_preservation_equations a, x.2), (x.1 a • lie_preservation_equations a, t * x.2)]

theorem translate_weighted_pairs_zero_coordinate {a : ℕ} (ha : a ≠ 0) (t : padic_matrix_set_transform p) {u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)} (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ translate_weighted_pairs a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem assemble_translated_terms (a : ℕ) (t : padic_matrix_set_transform p) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) (l : ℕ) :
    assemble_padic_terms (translate_weighted_pairs a t u) l = if l = a then WittVector.teichmuller p t * assemble_padic_terms u l else assemble_padic_terms u l := by
  induction u with
  | nil => simp [translate_weighted_pairs, assemble_padic_terms_nil]
  | cons x u ih =>
    rw [translate_weighted_pairs, List.flatMap_cons, ← translate_weighted_pairs, assemble_padic_terms_append, assemble_padic_terms_cons, assemble_padic_terms_cons, assemble_padic_terms_nil,
      assemble_padic_terms_cons]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, assemble_family_apply, ih, map_mul, add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem teichmuller_update_compatible {a : ℕ} (t : padic_matrix_set_transform p) {u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)} {w : prime_residue_space_3 p}
    (h : (assemble_padic_terms u).SubmodulePreorder (m + 1) w) :
    (assemble_padic_terms (translate_weighted_pairs a t u)).SubmodulePreorder (m + 1) (w.update a (WittVector.teichmuller p t * w a)) := fun l => by
  rw [assemble_translated_terms, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def padic_sequence_hom (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : prime_power_coordinate_family p m ℕ := u.map fun x => (x.1, fun i => pam_100 i x.2)

def padic_sequence_measure_space (a : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : ideal_measure_space (ℕ → padic_matrix_set_transform p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • exists_integral_commutator_expansion fun i => pam_100 i x.2).sum

def transform_product_index (a : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : automorphic_subspace p m ℕ :=
  exists_local_analytic_test (u.map fun x => (x.1 - x.1 a • lie_preservation_equations a, fun i => pam_100 i x.2))

theorem int_cast_val_smul (c : ZMod (p ^ (m + 1))) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem transform_product_decomposition (a : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    exists_local_analytic_test (padic_sequence_hom u) = cont_diff_at_smul_fderiv_apply (padic_sequence_measure_space a u) (lie_preservation_equations a) + transform_product_index a u := by
  induction u with
  | nil => simp [padic_sequence_hom, padic_sequence_measure_space, transform_product_index, exists_local_analytic_test, jacobian_criterion_of_coordinate_powers_zero_left]
  | cons x u ih =>
    simp only [padic_sequence_hom, padic_sequence_measure_space, transform_product_index, List.map_cons, List.sum_cons, finsupp_of_cons] at ih ⊢
    rw [ih, jacobian_criterion_add, commutator_expansion_zsmul, int_cast_val_smul]
    have e : (Finsupp.single (fun i => pam_100 i x.2) x.1 : automorphic_subspace p m ℕ) =
        Finsupp.single (fun i => pam_100 i x.2) (x.1 a • lie_preservation_equations a) +
          Finsupp.single (fun i => pam_100 i x.2) (x.1 - x.1 a • lie_preservation_equations a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem transform_product_index_self (a : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) (s : ℕ → padic_matrix_set_transform p) : transform_product_index a u s a = 0 := by
  classical
  induction u with
  | nil => simp [transform_product_index, exists_local_analytic_test]
  | cons x u ih =>
    simp only [transform_product_index, List.map_cons, finsupp_of_cons] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem padic_transform_level_mul (D : ℕ) (t s : padic_matrix_set_transform p) : pam_100 D (t * s) = pam_100 D t * pam_100 D s :=
  map_mul _ t s

theorem smul_commutator_expansion_mul (r s : ℕ → padic_matrix_set_transform p) (z : ℤ) : exists_integral_commutator_expansion r * (z • exists_integral_commutator_expansion s) = z • exists_integral_commutator_expansion (r * s) := by
  rw [mul_smul_comm, exists_integral_commutator_expansion, exists_integral_commutator_expansion, exists_integral_commutator_expansion, MonoidAlgebra.single_mul_single, one_mul]

theorem unit_transform_decomposition (a : ℕ) (t : (padic_matrix_set_transform p)ˣ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    exists_local_analytic_test (padic_sequence_hom (translate_weighted_pairs a (t : padic_matrix_set_transform p) u)) =
      cont_diff_at_smul_fderiv_apply ((exists_integral_commutator_expansion fun i => ((transform_padic_unit i t : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p)) * padic_sequence_measure_space a u) (lie_preservation_equations a) + transform_product_index a u := by
  induction u with
  | nil => simp [padic_sequence_hom, translate_weighted_pairs, padic_sequence_measure_space, transform_product_index, exists_local_analytic_test, jacobian_criterion_of_coordinate_powers_zero_left]
  | cons x u ih =>
    have e : (fun i => pam_100 i ((t : padic_matrix_set_transform p) * x.2)) =
        (fun i => ((transform_padic_unit i t : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p)) * fun i => pam_100 i x.2 :=
      funext fun i => padic_transform_level_mul i _ _
    simp only [padic_sequence_hom, translate_weighted_pairs, padic_sequence_measure_space, transform_product_index, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_cons, analytic_test_append, finsupp_of_cons] at ih ⊢
    rw [ih, mul_add, jacobian_criterion_add, smul_commutator_expansion_mul, commutator_expansion_zsmul, int_cast_val_smul, ← e, show exists_local_analytic_test ([] : prime_power_coordinate_family p m ℕ) = 0 from rfl]
    abel

section Points
variable {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

def lattice_term_vectors (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) (D : ℕ) : Ω.F := X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u)

def exists_padic_term_list_for_residue (w : prime_residue_space_3 p) (y : Ω.F) : Prop := ∃ u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p), (∀ x ∈ u, x.1 0 = 0) ∧
  (assemble_padic_terms u).SubmodulePreorder (m + 1) w ∧ filtration_converges_at_prime p (lattice_term_vectors X u) y

def prime_residue_value (w : prime_residue_space_3 p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (exists_padic_term_list_for_residue X w)

omit [Fact p.Prime] in
theorem filtration_convergence_trans {L : Type} [CompleteValuedLattice L] {x x' : ℕ → Mri_100 L} {y : Mri_100 L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, SquareCornerBounds (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : filtration_converges_at_prime p x' y) : filtration_converges_at_prime p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem filtration_converges_of_lattice (lim : prime_measure_square_corner_bounds) (hcg : submodule_prime_residue_condition X) (hca : submodule_prime_residue_hypothesis X)
    (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) (w : prime_residue_space_3 p) (hu : ∀ x ∈ u, x.1 0 = 0) (hw : (assemble_padic_terms u).SubmodulePreorder (m + 1) w) :
    filtration_converges_at_prime p (lattice_term_vectors X u) (prime_residue_value X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (lattice_term_vectors X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := exists_padic_term_list_for_residue X w) ⟨y, u, hu, hw, hy⟩
  exact filtration_convergence_trans (hcg u u' hu hu' (submodule_preorder_trans hw (inverse_perm_agrees hw'))) hl

theorem fiber_action_equivariant (lim : prime_measure_square_corner_bounds) (hcg : submodule_prime_residue_condition X) (hca : submodule_prime_residue_hypothesis X) (g : fib_100 p m) (w : prime_residue_space_3 p)
    (hw : w 0 = 0) (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (hH : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) :
    X.a g • prime_residue_value X w = prime_residue_value X (fiber_action g w) := by
  obtain ⟨u, hu, hc⟩ := projective_chain_estimate (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact preserves_zero_coordinate hH (hu y hy)
  have exists_full_root_presentation : filtration_converges_at_prime p (lattice_term_vectors X (u.map fun x => (g.1 x.1, x.2))) (X.a g • prime_residue_value X w) := by
    obtain ⟨c, hc'⟩ := filtration_converges_of_lattice X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : lattice_term_vectors X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • lattice_term_vectors X u D := by
      rw [lattice_term_vectors, lattice_term_vectors, span_power_bound_invariant X hg hH]
      simp [transform_weighted_pairs, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ exists_full_root_presentation (filtration_converges_of_lattice X lim hcg hca _ _ hu'
    (submodule_preorder_trans (inverse_perm_agrees (assemble_padic_terms_equivariant g u)) (fiber_action_monotone g hc)))

theorem translated_pairs_action_estimate {a : ℕ} (ha : a ≠ 0) (t : (padic_matrix_set_transform p)ˣ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, SquareCornerBounds (unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • lattice_term_vectors X u D)
      (lattice_term_vectors X (translate_weighted_pairs a (t : padic_matrix_set_transform p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.degree_bound_congruent_up_to_unit (padic_sequence_hom u)).smul fun D i => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit i t))
  rw [transform_product_decomposition a u] at s₁
  have s₂ := X.commutator_translation_identity ha (padic_sequence_measure_space a u) (transform_product_index_self a u) fun i => transform_padic_unit i t
  have s₃ := X.degree_bound_congruent_up_to_unit (padic_sequence_hom (translate_weighted_pairs a (t : padic_matrix_set_transform p) u))
  rw [unit_transform_decomposition a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p), ∀ D, X.bounded_comparison_of_total_degree (padic_sequence_hom v) D D = lattice_term_vectors X v D := fun v D => by
    simp [EquivariantPrimeFamily.bounded_comparison_of_total_degree, prime_power_coordinate_family.at, padic_sequence_hom, lattice_term_vectors, transform_weighted_pairs, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem padic_unit_action_update_estimate (lim : prime_measure_square_corner_bounds) (hcg : submodule_prime_residue_condition X) (hca : submodule_prime_residue_hypothesis X) {a : ℕ} (t : (padic_matrix_set_transform p)ˣ)
    (w : prime_residue_space_3 p) (ha : a ≠ 0) (hw : w 0 = 0) :
    filtration_converges_at_prime p (fun D => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • prime_residue_value X w)
      (prime_residue_value X (w.update a (WittVector.teichmuller p (t : padic_matrix_set_transform p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := projective_chain_estimate (m := m) w hw
  obtain ⟨c₁, h₁⟩ := filtration_converges_of_lattice X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := translated_pairs_action_estimate X ha t u
  obtain ⟨c₃, h₃⟩ := filtration_converges_of_lattice X lim hcg hca _ _ (translate_weighted_pairs_zero_coordinate ha _ hu) (teichmuller_update_compatible (t : padic_matrix_set_transform p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end prime_residue_condition_58

open prime_residue_condition_58 in
theorem prime_residue_condition_holds_9 : prime_residue_condition_58 := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := prime_residue_value X
           word := fun u w hu hw => filtration_converges_of_lattice X lim hcg hca u w hu hw
           move := fun g w hw hg hH => fiber_action_equivariant X lim hcg hca g w hw hg hH
           witt_transform_of_linear_independent := fun a t w ha hw => padic_unit_action_update_estimate X lim hcg hca t w ha hw }⟩

end ExtendedRiemannHypothesis_1.PrimeReduction_3
