module

public import P.Core_M98568

@[expose] public section

open Finsupp
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra_2
variable {q : ℕ} (ι : ℕ ↪ ℕ)

theorem factorial_exp_bound_inj {l l' : ℕ} : sum_sq_norm_inner_matrix_mul_vec_eq q l = sum_sq_norm_inner_matrix_mul_vec_eq q l' ↔ l = l' := ⟨congrArg Prod.snd, congrArg _⟩

theorem coordinate_eq_iff (hq : 2 ≤ q) {l : ℕ} {ω ω' : characteristic_locus} : exists_geometric_bound_of_generators q l ω = exists_geometric_bound_of_generators q l ω' ↔ ω (sum_sq_norm_inner_matrix_mul_vec_eq q l) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq q l) := by
  refine ⟨fun h => Fin.ext ?_, fun h => by rw [exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, h]⟩
  have lt : ∀ ω : characteristic_locus, (ω (sum_sq_norm_inner_matrix_mul_vec_eq q l) : ℕ) < q := fun ω => (ω (sum_sq_norm_inner_matrix_mul_vec_eq q l)).2.trans_eq (Nat.sub_add_cancel hq)
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω')] at this

variable (q) in
def ev (ω : characteristic_locus) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q := linearCombination (ZMod q) fun l => exists_geometric_bound_of_generators q (ι l) ω
theorem eval_single_witt_coordinate (ω : characteristic_locus) (l : ℕ) : ev q ι ω (single l 1) = exists_geometric_bound_of_generators q (ι l) ω := by simp [ev]
theorem ev_eq_of_truncate_eq {ω ω' : characteristic_locus} {a : ℕ →₀ ZMod q} (h : ∀ l ∈ a.support, ω (sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq q (ι l))) :
    ev q ι ω a = ev q ι ω' a :=
  Finsupp.sum_congr fun l hl => by simp only [exists_geometric_bound_of_generators, h l hl]

open Classical in
def exists_zero_free_specialization (ω : characteristic_locus) (x : ℕ → ZMod q) : characteristic_locus := fun n =>
  if h : ∃ l, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n
theorem specialization_eq_of_index_avoided (ω : characteristic_locus) (x : ℕ → ZMod q) {n : prime_measure_index} (h : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) ≠ n) : exists_zero_free_specialization ι ω x n = ω n :=
  dite_eq_right (not_exists.2 h)
theorem recover_specialization_coordinate (hq : 2 ≤ q) (ω : characteristic_locus) (x : ℕ → ZMod q) (l : ℕ) : exists_geometric_bound_of_generators q (ι l) (exists_zero_free_specialization ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩
  have h : ∃ l', sum_sq_norm_inner_matrix_mul_vec_eq q (ι l') = sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) := ⟨l, rfl⟩
  have size : SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)) = q := Nat.sub_add_cancel hq
  rw [exists_geometric_bound_of_generators, exists_zero_free_specialization, dite_eq_left h, ι.injective (factorial_exp_bound_inj.1 h.choose_spec), Fin.val_ofNat, size, ZMod.natCast_mod,
    ZMod.natCast_zmod_val]
theorem sequence_ext_of_generators (hq : 2 ≤ q) {ω ω' : characteristic_locus} (h : ∀ l, exists_geometric_bound_of_generators q (ι l) ω = exists_geometric_bound_of_generators q (ι l) ω')
    (h' : ∀ n, (∀ l, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := by
  funext n
  by_cases hn : ∃ l, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) = n
  · obtain ⟨l, rfl⟩ := hn
    exact (coordinate_eq_iff hq).1 (h l)
  · exact h' n (not_exists.1 hn)

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : characteristic_locus) : characteristic_locus := exists_zero_free_specialization ι ω fun l => ev q ι ω (f (single l 1))
theorem eval_pull (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : characteristic_locus) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := by
  refine LinearMap.congr_fun (f := ev q ι (pull ι f ω)) (g := ev q ι ω ∘ₗ f) (lhom_ext' fun l => ?_) a
  ext
  simp [eval_single_witt_coordinate, pull, recover_specialization_coordinate ι hq]
theorem pull_one (hq : 2 ≤ q) (ω : characteristic_locus) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  sequence_ext_of_generators ι hq (fun l => by rw [← eval_single_witt_coordinate, eval_pull ι hq, Module.End.one_apply, eval_single_witt_coordinate]) fun _ => specialization_eq_of_index_avoided ι _ _
theorem pull_mul (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : characteristic_locus) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) := by
  refine sequence_ext_of_generators ι hq (fun l => ?_) fun n hn => ?_
  · rw [← eval_single_witt_coordinate, ← eval_single_witt_coordinate, eval_pull ι hq, eval_pull ι hq, eval_pull ι hq, Module.End.mul_apply]
  · rw [pull, pull, pull, specialization_eq_of_index_avoided ι _ _ hn, specialization_eq_of_index_avoided ι _ _ hn, specialization_eq_of_index_avoided ι _ _ hn]

def arithmeticAction_1 (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm characteristic_locus where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by rw [← pull_mul ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact pull_one ι hq ω
      right_inv ω := by rw [← pull_mul ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact pull_one ι hq ω }
  map_one' := Equiv.ext (pull_one ι hq)
  map_mul' g h := Equiv.ext (pull_mul ι hq h.symm.toLinearMap g.symm.toLinearMap)
theorem eval_arithmetic_action_1 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : characteristic_locus) (a : ℕ →₀ ZMod q) :
    ev q ι ((arithmeticAction_1 ι hq g).symm ω) a = ev q ι ω (g a) := eval_pull ι hq _ ω a
theorem inverse_action_fixed_off_range (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : characteristic_locus) {n : prime_measure_index}
    (h : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) ≠ n) : (arithmeticAction_1 ι hq g).symm ω n = ω n :=
  specialization_eq_of_index_avoided ι ω (fun l => ev q ι ω (g (single l 1))) h

theorem permutation_fixed_coordinates (hq : 2 ≤ q) {π : Equiv.Perm characteristic_locus} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (filtered_piece_le_homogeneous_image : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a)) (other : ∀ ω n, (∀ l, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) ≠ n) → π.symm ω n = ω n)
    {T : Finset ℕ} (nonproportional_of_distinct_unit_residues : ∀ l ∉ T, g (single l 1) = single l 1) (mab_100 : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)) := by
  refine Renaming.exi_104 (g := π.symm) ⟨fun ω => funext fun ⟨n, hn⟩ => ?_, fun ω ω' h => funext fun ⟨n, hn⟩ => ?_⟩
  · by_cases e : ∃ l, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) = n
    · obtain ⟨l, rfl⟩ := e
      refine (coordinate_eq_iff hq).1 ?_
      rw [← eval_single_witt_coordinate, filtered_piece_le_homogeneous_image, nonproportional_of_distinct_unit_residues l fun hl => hn (Finset.mem_image_of_mem _ hl), eval_single_witt_coordinate]
    · exact other ω n (not_exists.1 e)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    refine (coordinate_eq_iff hq).1 ?_
    rw [← eval_single_witt_coordinate, ← eval_single_witt_coordinate, filtered_piece_le_homogeneous_image, filtered_piece_le_homogeneous_image]
    exact ev_eq_of_truncate_eq ι fun k hk => congrFun h ⟨_, Finset.mem_image_of_mem _ (mab_100 l hl hk)⟩

end Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra_2
