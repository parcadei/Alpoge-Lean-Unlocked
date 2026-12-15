module

public import P.LocalPrimeConditionOfGluing_M26387
public import P.IsAlgebraicOfPolynomialRelation_M18057
public import P.TendstoOfFlatValuationTransfer_M22993
public import P.ExistsRootReflectionMatrix_M22305
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.ExistsFractionOfAdjoinEq_M60767

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)
open Matrix

namespace mem_of_admissible_residue_vanishing

variable {p : ℕ} [Fact p.Prime]

def eventually_transfer_to_alg_closed_fields {B : Type} [Fintype B] (ν : B → ℕ) (x : B → witt_vector_ring p) : prime_residue_space_3 p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def weighted_witt_matrix_condition {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (prime_residue_space_3 p)) (M : Matrix B B (witt_vector_ring p)) : Prop :=
  ∀ x : B → witt_vector_ring p, eventually_transfer_to_alg_closed_fields ν x ∈ C → eventually_transfer_to_alg_closed_fields ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem transfer_apply_of_injective_slot (hν : ν.Injective) (x : B → witt_vector_ring p) (b : B) : eventually_transfer_to_alg_closed_fields ν x (ν b) = x b := by
  rw [eventually_transfer_to_alg_closed_fields, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem extend_eq_zero_of_not_mem_range (x : B → witt_vector_ring p) {l : ℕ} (hl : l ∉ Set.range ν) : eventually_transfer_to_alg_closed_fields ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem coefficient_eq_zero_of_not_attained (x : B → witt_vector_ring p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : eventually_transfer_to_alg_closed_fields ν x l = 0 :=
  extend_eq_zero_of_not_mem_range x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem transfer_specialization (hν : ν.Injective) {w : prime_residue_space_3 p} {x : B → witt_vector_ring p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = eventually_transfer_to_alg_closed_fields ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, transfer_apply_of_injective_slot hν]
  · rw [h' l hl, extend_eq_zero_of_not_mem_range x hl]

theorem assemble_family_apply {m : ℕ} (a : weighted_polynomial_submodule_of_lattice_pairs p m) (l : ℕ) : assemble_polynomial_family a l = ((a l).val : witt_vector_ring p) := by
  simp [assemble_polynomial_family]

theorem assemble_polynomial_family_single {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    assemble_polynomial_family (Finsupp.single l c) = Finsupp.single l (c.val : witt_vector_ring p) := by
  ext k
  rw [assemble_family_apply]
  by_cases h : l = k <;> simp [h]

theorem assemble_polynomial_family_basis {m : ℕ} (l : ℕ) : assemble_polynomial_family (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [assemble_polynomial_family_single, ZMod.val_one, Nat.cast_one]

theorem fiber_action_update_index_pair {m : ℕ} (j : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (w : prime_residue_space_3 p) :
    fiber_action (update_index_pair j u) w = w + w j • assemble_polynomial_family (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, assemble_polynomial_family ((update_index_pair j u).1 (lie_preservation_equations l)) =
      Finsupp.single l 1 + if l = j then assemble_polynomial_family (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [update_basis_eq_add_erase, ↓reduceIte]
      ext k
      rw [assemble_family_apply, Finsupp.add_apply, Finsupp.add_apply, assemble_family_apply]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [update_preserves_other_lie_equations u hl, hl, ↓reduceIte, add_zero, assemble_polynomial_family_basis]
  unfold fiber_action
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem prime_pow_dvd_val_sub {m : ℕ} (c : ℤ) :
    (p : witt_vector_ring p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_ring p) - (c : witt_vector_ring p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (witt_vector_ring p)).map_dvd h

omit [Fact p.Prime] in
theorem update_fixes_hyperplane {m j f : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (hu : u f = 0) : aeval_preserves_congruence (update_index_pair j u) (hyp 1 f) = hyp 1 f :=
  map_eq_of_mem_iff fun v => by
    rw [mem_hyp_one_iff_1, mem_hyp_one_iff_1, transvection_apply_1, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem transvection_mul_vec_apply [DecidableEq B] (a b : B) (c : witt_vector_ring p) (x : B → witt_vector_ring p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply, Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (prime_residue_space_3 p)}

theorem matrix_action_congr_mod_prime_pow (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : prime_residue_space_3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.SubmodulePreorder (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (witt_vector_ring p)} (hgh : ∀ a b, (p : witt_vector_ring p) ^ (m + 1) ∣ g a b - h a b) (hg : weighted_witt_matrix_condition ν C g) :
    weighted_witt_matrix_condition ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => coefficient_eq_zero_of_not_attained _ (hF f hf))
    (fun f hf => coefficient_eq_zero_of_not_attained _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [transfer_apply_of_injective_slot hν, transfer_apply_of_injective_slot hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [extend_eq_zero_of_not_mem_range _ hl, extend_eq_zero_of_not_mem_range _ hl, sub_zero]
    exact dvd_zero _

theorem residue_closure_of_moves [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : prime_residue_space_3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.SubmodulePreorder (m + 1) v' → v' ∈ C)
    (homogeneous_component_mem_move : ∀ (g : fib_100 p m) (v : prime_residue_space_3 p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (lie_preservation_equations f) = lie_preservation_equations f ∧ aeval_preserves_congruence g (hyp 1 f) = hyp 1 f) → fiber_action g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : weighted_witt_matrix_condition ν C (transvection a b (c : witt_vector_ring p)) := by
  intro x hx
  have eva_108 : ν a ≠ ν b := hν.ne hab
  have h_mem_816 : ∀ f ∈ F, eventually_transfer_to_alg_closed_fields ν x f = 0 := fun f hf => coefficient_eq_zero_of_not_attained _ (hF f hf)
  have hm := homogeneous_component_mem_move (update_index_pair (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx h_mem_816 fun f hf =>
    ⟨update_preserves_other_lie_equations _ (hF f hf b).symm, update_fixes_hyperplane (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [fiber_action_update_index_pair, Finsupp.erase_single_ne eva_108.symm, assemble_polynomial_family_single, transfer_apply_of_injective_slot hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => coefficient_eq_zero_of_not_attained _ (hF f hf)) fun l => ?_
  · simp [h_mem_816 f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [transfer_apply_of_injective_slot hν, transvection_mul_vec_apply, Finsupp.add_apply, transfer_apply_of_injective_slot hν, Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : witt_vector_ring p),
          ← mul_sub]
        exact (prime_pow_dvd_val_sub c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, extend_eq_zero_of_not_mem_range _ hl, extend_eq_zero_of_not_mem_range _ hl, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem stabilizer_of_coordinate_scaling [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (eval_weighted_homogeneous_smul_1 : ∀ (a : ℕ) (t : (padic_matrix_set_transform p)ˣ) (v : prime_residue_space_3 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : padic_matrix_set_transform p) * v a) ∈ C) (a : B) (t : (padic_matrix_set_transform p)ˣ) :
    weighted_witt_matrix_condition ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : padic_matrix_set_transform p)))) := by
  intro x hx
  have hs := eval_weighted_homogeneous_smul_1 (ν a) t _ hx (fun f hf => coefficient_eq_zero_of_not_attained _ (hF f hf)) fun h => hF _ h a rfl
  convert hs using 1
  symm
  refine transfer_specialization hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, transfer_apply_of_injective_slot hν, transfer_apply_of_injective_slot hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, extend_eq_zero_of_not_mem_range _ hl]

end mem_of_admissible_residue_vanishing

open mem_of_admissible_residue_vanishing in
theorem prime_residue_finiteness : mem_of_admissible_residue_vanishing := by
  intro h_loc_14366 h_mem_2065 p _ m F C hint hcong homogeneous_component_mem_move eval_weighted_homogeneous_smul_1 v wed_100 h_loc_12629
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have exi_115 : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ exi_115)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ exi_115)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (h_loc_12629 _ hf)
  let w : Matrix Unit v.support (witt_vector_ring p) := fun _ l => v l
  have hw : IntegralDifferentialBasis w := by
    obtain ⟨analytic_at_of_local_condition, hlo_200⟩ := wed_100
    rw [IntegralDifferentialBasis, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨analytic_at_of_local_condition, Finsupp.mem_support_iff.2 hlo_200.ne_zero⟩
    exact (hlo_200.map WittVector.constantCoeff).ne_zero (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, height_bihomogeneous_le⟩ := h_mem_2065 p v.support Unit w hw
  have hQ := (h_loc_14366 p (m + 1) (Option v.support) (weighted_witt_matrix_condition ν C)
    (fun a b c hab => residue_closure_of_moves hν hF hcong homogeneous_component_mem_move hab c) (fun a t => stabilizer_of_coordinate_scaling hν hF eval_weighted_homogeneous_smul_1 a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => matrix_action_congr_mod_prime_pow hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : eventually_transfer_to_alg_closed_fields ν (Pi.single r 1) ∈ C := by
    have hmem := hint (lie_preservation_equations (ν r)) ⟨transform_function_pair p m 0 (ν r), by simp [PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, swap_apply_generator]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [assemble_polynomial_family_basis] at hmem
    convert hmem using 1
    symm
    refine transfer_specialization hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine transfer_specialization hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, exi_115, r, (height_bihomogeneous_le ()).1]
    · simp [ν, r, (height_bihomogeneous_le ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
