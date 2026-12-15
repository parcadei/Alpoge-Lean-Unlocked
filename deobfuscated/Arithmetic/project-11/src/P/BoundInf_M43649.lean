import P.BoundedAdjointLattice_M66795

noncomputable section

namespace ExplicitBounds_1.determinant_system_condition
open Ari_102 w_arith
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem index_condition_mono {ι V : Type} {k k' : ℕ} (h : k ≤ k') :
    ∀ a : w_arith.SevenIndexConstraint ι V, a.AffineRelationSystem k → a.AffineRelationSystem k'
  | .t _ _ _, ⟨hT, h0, hθ⟩ => ⟨hT, h0, hθ.trans (by exact_mod_cast h)⟩
  | .c _ _, ⟨hω, h_loc_10146, h0, hγ⟩ => ⟨hω, h_loc_10146, h0, hγ.trans (by exact_mod_cast h)⟩

private theorem bound_inf {α : Type} (x y : BoundedLatticePairs α) : matrix_list_prod_bound (x ⊓ y) = matrix_list_prod_bound x + matrix_list_prod_bound y := rfl

private theorem list_product_bound_eq_sum {α : Type} (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) :
    matrix_list_prod_bound (BoundedLatticePairs.fold_lattice_pairs x₀ l) = (l.map matrix_list_prod_bound).sum + matrix_list_prod_bound x₀ := by
  induction l with
  | nil => simp [BoundedLatticePairs.fold_lattice_pairs]
  | cons y l ih =>
    change matrix_list_prod_bound y + matrix_list_prod_bound (BoundedLatticePairs.fold_lattice_pairs x₀ l) = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem sum_map_flat_map {α β : Type} (g : α → List β) (c : β → ℕ) (l : List α) :
    ((l.flatMap g).map c).sum = (l.map fun a => ((g a).map c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem prime_residue_principle_1 : prime_modular_condition_4 := by
  intro T hT k' hk r hr
  have h_loc_23798 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hsize : matrix_list_prod_bound (r.K T.o) ≤ T.k :=
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size
  have h_loc_19076 : (r.K T.o).box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem T.k) := hK.mono fun _ ha => ha.1
  rw [WeightedFiniteSupport.K, BoundedLatticePairs.box_principle_fold] at h_loc_19076
  obtain ⟨⟨-, -, h_ne_zero_669, hγ⟩, h_loc_7789⟩ := h_loc_19076
  have h_le_4076 := hsize
  rw [WeightedFiniteSupport.K, list_product_bound_eq_sum] at h_le_4076
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  refine ⟨hS.mono (index_condition_mono hk), hK.mono fun a ha => index_condition_mono hk a ha.1, hsize, h_ne_zero_669,
    hγ, ?_, fun f hf => ?_⟩
  · have hlen := List.length_le_sum_of_one_le
      ((r.pl.map
          fun f => f.P ⊓ BoundedLatticePairs.atom (SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ))).map matrix_list_prod_bound)
      (by simp [Pri_101.prime_power_bound_condition.one_le_list_prod_bound])
    simp only [List.length_map] at hlen
    omega
  · have hmem := List.mem_map_of_mem (f := fun f : w_arith.Pad_200 T.ι T.V =>
      f.P ⊓ BoundedLatticePairs.atom (SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ))) hf
    obtain ⟨hP, -, -, h_arg_10061⟩ := h_loc_7789 _ hmem
    have h_loc_32 := List.le_sum_of_mem (List.mem_map_of_mem (f := matrix_list_prod_bound) hmem)
    rw [bound_inf] at h_loc_32
    exact ⟨(hg f hf).2, by linarith, hP.mono (index_condition_mono hk), by omega,
      ⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans h_loc_23798⟩⟩

theorem prime_residue_condition_11 : prime_residue_hypothesis_3 := by
  intro hW h_loc_5159 h_arg_13733 hR hQ T s m h
  have szp_100 : ∀ x ∈ lattice_pair_list T s, x.box_parametrization_principle (residue_space.BoundedAdjointLattice T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    have hS : (rescale_lattice_pairs T s true r.S).box_parametrization_principle (residue_space.BoundedAdjointLattice T m) :=
      (h_arg_13733 T s m h r.z r.T r.θ (h.height_parameters.rule r hr).1).mono
          fun _ ha => ha.1
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨f, hf, rfl | rfl⟩
    · exact hS
    · exact ⟨hS, (h_loc_5159 T s m h _ (h.height_parameters.rule r hr).2.1).mono fun _ ha => ha.1⟩
    · exact ⟨hS, (h_loc_5159 T s m h _ ((hR T h.height_parameters r hr).2 f hf).1).mono fun _ ha => ha.1⟩
    · have ht := ((hQ T h.height_parameters T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
      exact ⟨hS, (h_arg_13733 T s m h r.z {f.ϖ} r.θ ht).mono fun _ ha => ha.1⟩
  set c := 7 * m ^ 2
  have height_linear_forms_le : ∀ b x, matrix_list_prod_bound (rescale_lattice_pairs T s b x) ≤ c * matrix_list_prod_bound x := hW T s m h
  have h_le_1900 : ∀ b a, matrix_list_prod_bound (rescale_lattice_pairs T s b (.atom a)) ≤ c := fun b a => by
    simpa [matrix_list_prod_bound] using height_linear_forms_le b (.atom a)
  have h_le_3987 : ((lattice_pair_list T s).map matrix_list_prod_bound).sum ≤ 35 * m ^ 3 := calc
    ((lattice_pair_list T s).map matrix_list_prod_bound).sum ≤ (T.rules.map fun r => c * 3 * matrix_list_prod_bound (r.K T.o)).sum := by
      rw [lattice_pair_list, sum_map_flat_map]
      refine List.sum_le_sum fun r hr => ?_
      have hS : matrix_list_prod_bound (rescale_lattice_pairs T s true r.S) ≤ c := h_le_1900 true _
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, bound_inf, sum_map_flat_map]
      calc _ ≤ c + (c + c * matrix_list_prod_bound (r.K T.o) + (r.pl.map
          fun f => 2 * c * (matrix_list_prod_bound f.P + 1)).sum) := by
            refine add_le_add hS (add_le_add (add_le_add hS (height_linear_forms_le _ _)) (List.sum_le_sum ?_))
            intro f _
            rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
              List.sum_nil, bound_inf, bound_inf]
            have := height_linear_forms_le false f.P
            have := h_le_1900 true (.t r.z {f.ϖ} r.θ)
            have := Nat.mul_le_mul_left c (Pri_101.prime_power_bound_condition.one_le_list_prod_bound f.P)
            linarith
        _ = c * 3 * matrix_list_prod_bound (r.K T.o) := by
            rw [List.sum_map_mul_left, (hR T h.height_parameters r hr).1]
            ring
    _ = c * 3 * (T.rules.map fun r => matrix_list_prod_bound (r.K T.o)).sum := List.sum_map_mul_left ..
    _ ≤ c * 3 * m := Nat.mul_le_mul_left _ (h.height_parameters.size.trans h.jet_submodule_le)
    _ = 21 * m ^ 3 := by simp only [c]; ring
    _ ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  refine ⟨fun x hx => ⟨szp_100 x hx, (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans h_le_3987⟩,
    h_le_3987, fun r hr => ?_⟩
  have hmem : ∀ x, x ∈ _ → x ∈ lattice_pair_list T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨hmem _ List.mem_cons_self, hmem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun f hf => ⟨hmem _ ?_, hmem _ ?_⟩⟩ <;>
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩))

end ExplicitBounds_1.determinant_system_condition
