module
public import P.SubmodulePreorder_M44948
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.PairedIntegralsEqDiagonal_M19709
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.RecursiveWeightBoundZero_M39982
public import P.ExistsUniformValuationBoundOfIsAlgebra_M30984
public import P.ContDiffAtSmulFderivApply_M61821

@[expose] public section

open Filter
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102 Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)
namespace prime_residue_condition_58
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem prime_pow_dvd_witt_lift_sub {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : witt_vector_ring p) ^ (m + 1) ∣ (x.val : witt_vector_ring p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (witt_vector_ring p)) e.symm.dvd
  simpa using d

theorem prime_dvd_of_zero_witt_coeff (z : witt_vector_ring p) (h : z.coeff 0 = 0) : (p : witt_vector_ring p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : witt_vector_ring p) ^ n * b, by ring⟩

theorem exists_indep_uniform_split (x : witt_vector_ring p) (n : ℕ) : ∃ L : List (ℕ × padic_matrix_set_transform p),
    (p : witt_vector_ring p) ^ n ∣ x - (L.map fun d => (p : witt_vector_ring p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := prime_dvd_of_zero_witt_coeff (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : witt_vector_ring p) ^ n * hy

theorem residue_preorder_refl (v : prime_residue_space_3 p) : v.SubmodulePreorder (m + 1) v := fun l => by simp

theorem inverse_perm_agrees {v v' : prime_residue_space_3 p} (h : v.SubmodulePreorder (m + 1) v') : v'.SubmodulePreorder (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem submodule_preorder_trans {v v' v'' : prime_residue_space_3 p} (h : v.SubmodulePreorder (m + 1) v') (h' : v'.SubmodulePreorder (m + 1) v'') :
    v.SubmodulePreorder (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem submodule_preorder_add {v v' w w' : prime_residue_space_3 p} (h : v.SubmodulePreorder (m + 1) v') (h' : w.SubmodulePreorder (m + 1) w') :
    (v + w).SubmodulePreorder (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem submodule_preorder_smul (c : witt_vector_ring p) {v v' : prime_residue_space_3 p} (h : v.SubmodulePreorder (m + 1) v') : (c • v).SubmodulePreorder (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem assemble_family_apply (a : weighted_polynomial_submodule_of_lattice_pairs p m) (l : ℕ) : assemble_polynomial_family a l = ((a l).val : witt_vector_ring p) := rfl

theorem assemble_padic_terms_nil : assemble_padic_terms ([] : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) = 0 := rfl

theorem assemble_padic_terms_cons (x : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    assemble_padic_terms (x :: u) = WittVector.teichmuller p x.2 • assemble_polynomial_family x.1 + assemble_padic_terms u := by
  simp [assemble_padic_terms]

theorem assemble_padic_terms_append (u u' : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : assemble_padic_terms (u ++ u') = assemble_padic_terms u + assemble_padic_terms u' := by
  simp [assemble_padic_terms]


def weighted_polynomial_pairs_1 (l : ℕ) (L : List (ℕ × padic_matrix_set_transform p)) : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • lie_preservation_equations l, d.2)

theorem assemble_weighted_pairs_of_le_succ (l : ℕ) (L : List (ℕ × padic_matrix_set_transform p)) : assemble_padic_terms (weighted_polynomial_pairs_1 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_ring p)).sum := by
  induction L with
  | nil => simp [weighted_polynomial_pairs_1, assemble_padic_terms_nil]
  | cons d L ih =>
    rw [weighted_polynomial_pairs_1, List.map_cons, assemble_padic_terms_cons, ← weighted_polynomial_pairs_1, ih, List.map_cons, List.sum_cons, Finsupp.single_add]
    congr 1
    simp only [assemble_polynomial_family, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem weighted_pairs_of_nonzero_index {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × padic_matrix_set_transform p)) : ∀ y ∈ weighted_polynomial_pairs_1 (m := m) l L, y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem teichmuller_sum_difference (L : List (ℕ × padic_matrix_set_transform p)) : (p : witt_vector_ring p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_ring p)).sum -
      (L.map fun d => (p : witt_vector_ring p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := prime_pow_dvd_witt_lift_sub (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1) (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : witt_vector_ring p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_ring p) -
        (p : witt_vector_ring p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_ring p) - (p : witt_vector_ring p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem assemble_weighted_pairs (l : ℕ) (x : witt_vector_ring p) : ∃ L : List (ℕ × padic_matrix_set_transform p),
    (assemble_padic_terms (weighted_polynomial_pairs_1 (m := m) l L)).SubmodulePreorder (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := exists_indep_uniform_split x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [assemble_weighted_pairs_of_le_succ]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (teichmuller_sum_difference (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem projective_chain_estimate (w : prime_residue_space_3 p) (hw : w 0 = 0) : ∃ u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p), (∀ y ∈ u, y.1 0 = 0) ∧
    (assemble_padic_terms u).SubmodulePreorder (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [assemble_padic_terms_nil]; exact residue_preorder_refl _⟩) ?_
  intro l x f hl hx ih hw
  have eq_zero_of_rat_mul_integral : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have hlo_200 : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (eq_zero_of_rat_mul_integral.resolve_right hlo_200)
  obtain ⟨L, hL⟩ := assemble_weighted_pairs (m := m) l x
  refine ⟨weighted_polynomial_pairs_1 l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact weighted_pairs_of_nonzero_index hlo_200 L y h
    · exact hu y h
  · rw [assemble_padic_terms_append]
    exact submodule_preorder_add hL hc

theorem fiber_action_add (g : fib_100 p m) (v v' : prime_residue_space_3 p) : fiber_action g (v + v') = fiber_action g v + fiber_action g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem fiber_action_smul (g : fib_100 p m) (c : witt_vector_ring p) (v : prime_residue_space_3 p) : fiber_action g (c • v) = c • fiber_action g v := by
  rw [fiber_action, Finsupp.sum_smul_index' fun k => zero_smul (witt_vector_ring p) (assemble_polynomial_family (g.1 (lie_preservation_equations k))), fiber_action, Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem fiber_action_sub (g : fib_100 p m) (v v' : prime_residue_space_3 p) : fiber_action g (v - v') = fiber_action g v - fiber_action g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem fiber_action_eq_sum (g : fib_100 p m) (v : prime_residue_space_3 p) (l : ℕ) :
    fiber_action g v l = v.sum fun k x => x * assemble_polynomial_family (g.1 (lie_preservation_equations k)) l := by
  rw [fiber_action, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem fiber_action_monotone (g : fib_100 p m) {v v' : prime_residue_space_3 p} (h : v.SubmodulePreorder (m + 1) v') :
    (fiber_action g v).SubmodulePreorder (m + 1) (fiber_action g v') := fun l => by
  rw [← Finsupp.sub_apply, ← fiber_action_sub, fiber_action_eq_sum, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem assemble_family_action_compatible (g : fib_100 p m) (a : weighted_polynomial_submodule_of_lattice_pairs p m) : (fiber_action g (assemble_polynomial_family a)).SubmodulePreorder (m + 1) (assemble_polynomial_family (g.1 a)) :=
  fun l => by
    have hs : (assemble_polynomial_family a).support ⊆ a.support := Finsupp.support_mapRange
    rw [fiber_action_eq_sum, Finsupp.sum_of_support_subset _ hs _ fun k _ => zero_mul (assemble_polynomial_family (g.1 (lie_preservation_equations k)) l), assemble_family_apply]
    simp only [assemble_family_apply]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (lie_preservation_equations k) l).val : ℕ) : ZMod (p ^ (m + 1))) = g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := prime_pow_dvd_witt_lift_sub key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem assemble_padic_terms_equivariant (g : fib_100 p m) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    (fiber_action g (assemble_padic_terms u)).SubmodulePreorder (m + 1) (assemble_padic_terms (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [assemble_padic_terms_nil, List.map_nil, assemble_padic_terms_nil, fiber_action, Finsupp.sum_zero_index]
    exact residue_preorder_refl _
  | cons x u ih =>
    rw [assemble_padic_terms_cons, fiber_action_add, fiber_action_smul, List.map_cons, assemble_padic_terms_cons]
    exact submodule_preorder_add (submodule_preorder_smul _ (assemble_family_action_compatible g x.1)) ih

end prime_residue_condition_58
end ExtendedRiemannHypothesis_1.PrimeReduction_3
