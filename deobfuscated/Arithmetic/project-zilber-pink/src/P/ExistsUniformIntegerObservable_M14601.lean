module
public import P.RealWeightKernel_M71284
import P.MeasureLiftAddErrorLe_M30674
import P.ExistsUniformAdjointResidualBound_M84161

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

private theorem generator_residue_bounds {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : characteristic_locus) : 0 ≤ exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q l) o ∧ exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q l) o < q := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨by simp only [exists_uniform_adjoint_residual_bound]; positivity, ?_⟩
  simp only [exists_uniform_adjoint_residual_bound]
  exact_mod_cast ZMod.val_lt _

private theorem integer_observable_bounds {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (o : characteristic_locus) :
    0 ≤ integer_observable H N' o ∧ integer_observable H N' o < H * N' := by
  obtain ⟨h1, h2⟩ := generator_residue_bounds hH 0 o
  obtain ⟨h3, h4⟩ := generator_residue_bounds hN 1 o
  simp only [integer_observable]
  constructor <;> nlinarith

theorem exists_uniform_integer_observable {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') [NeZero (H * N')] :
    ∃ X : characteristic_locus → ZMod (H * N'), siegel_uniformization_1 X ∧ exists_uniform_adjoint_residual_bound X = integer_observable H N' := by
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have hU : siegel_uniformization_1 (exi_114 (exists_geometric_bound_of_generators H 0) (exists_geometric_bound_of_generators N' 1)) :=
    uniform_pair_iff.2 ⟨ResidueSums.uniformization_of_modulus_ge_two hH 0, ResidueSums.uniformization_of_modulus_ge_two hN 1, ResidueSums.indep_coordinate_rest (by intro h; have h2 := congrArg Prod.snd h; simp [sum_sq_norm_inner_matrix_mul_vec_eq] at h2)⟩
  have hf : observable_relation (integer_observable H N') (exi_114 (exists_geometric_bound_of_generators H 0) (exists_geometric_bound_of_generators N' 1)) := by
    intro o o' h
    simp only [Prod.mk.injEq] at h
    simp only [integer_observable, exists_uniform_adjoint_residual_bound, h.1, h.2]
  have com_102 : ∀ o, ((integer_observable H N' o : ZMod (H * N')).val : ℤ) = integer_observable H N' o := by
    intro o
    obtain ⟨h1, h2⟩ := integer_observable_bounds hH hN o
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h1 (by exact_mod_cast h2)
  refine ⟨fun o => (integer_observable H N' o : ZMod (H * N')), ⟨(hU.1.smooth_curve_pair_function hf).comp _, fun c => ?_⟩, ?_⟩
  · have e1 : thi_100 (fun o => (integer_observable H N' o : ZMod (H * N')) = c) =
        thi_100 (fun o => ((exists_geometric_bound_of_generators H 0 o).val : ℤ) + (H : ℤ) * ((exists_geometric_bound_of_generators N' 1 o).val : ℤ) + 0 = (c.val : ℤ)) := by
      refine FiniteMeasureModels.frame_matrix_congr fun o => ?_
      constructor
      · intro h
        have := com_102 o
        rw [h] at this
        simp only [integer_observable, exists_uniform_adjoint_residual_bound] at this
        omega
      · intro h
        have h' : integer_observable H N' o = (c.val : ℤ) := by simp only [integer_observable, exists_uniform_adjoint_residual_bound]; omega
        rw [h']
        simp
    rw [e1, ResidueSums.residue_probability_eq_average (Z := fun _ => ()) hU (ResidueSums.indep_const_of_loc hU.1) 0 (fun _ a => a = (c.val : ℤ))]
    have e2 : ∀ a : ℤ, thi_100 (fun _ : characteristic_locus => a = (c.val : ℤ)) = if a = (c.val : ℤ) then 1 else 0 := by
      intro a
      split_ifs with h
      · exact FiniteMeasureModels.probability_eq_one_of_forall fun _ => h
      · exact FiniteMeasureModels.measure_eq_zero_of_forall_not fun _ => h
    simp only [e2]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq']
    have hc : (c.val : ℤ) ∈ Finset.Ico (0 : ℤ) (0 + (H : ℤ) * (N' : ℤ)) := by
      simp only [Finset.mem_Ico, zero_add]
      exact ⟨by positivity, by exact_mod_cast ZMod.val_lt c⟩
    rw [ite_cond_eq_true _ _ (eq_true hc), ZMod.card, Int.card_Ico]
    have ht : ((0 + (H : ℤ) * N') - 0).toNat = H * N' := by
      rw [zero_add, sub_zero, ← Nat.cast_mul, Int.toNat_natCast]
    rw [ht]
  · funext o
    exact com_102 o

theorem reindex_integer_coordinate_eq_neg {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g (integer_observable H N') = (fun o => integer_observable H N' o + (H : ℤ) * integer_coordinate_1 N' o) ∧
      prime_power_lift_condition_reindex g (integer_coordinate_1 N') = fun o => -integer_coordinate_1 N' o := by
  classical
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = N' - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, permute_prime_index τ (permute_prime_index τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = N' - 2
    · (simp only [permute_prime_index, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [permute_prime_index, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({sum_sq_norm_inner_matrix_mul_vec_eq N' 1, sum_sq_norm_inner_matrix_mul_vec_eq N' 2} : Finset prime_measure_index), permute_prime_index τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = N' - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [permute_prime_index, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [permute_prime_index, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : residue_coordinate_space := ⟨coordinatewise_perm τ, ⟨_, FiniteMeasureModels.renaming_of_fixed_complement inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : characteristic_locus), prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q l) o = ((o (permute_prime_index τ (sum_sq_norm_inner_matrix_mul_vec_eq q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [prime_power_lift_condition_reindex, Function.comp, exists_geometric_bound_of_generators, g]
    rw [FiniteMeasureModels.coordinate_perm_symm_apply]
  have e1 : permute_prime_index τ (sum_sq_norm_inner_matrix_mul_vec_eq N' 1) = sum_sq_norm_inner_matrix_mul_vec_eq N' 2 := by
    (simp only [permute_prime_index, sum_sq_norm_inner_matrix_mul_vec_eq, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : permute_prime_index τ (sum_sq_norm_inner_matrix_mul_vec_eq N' 2) = sum_sq_norm_inner_matrix_mul_vec_eq N' 1 := by
    (simp only [permute_prime_index, sum_sq_norm_inner_matrix_mul_vec_eq, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : permute_prime_index τ (sum_sq_norm_inner_matrix_mul_vec_eq H 0) = sum_sq_norm_inner_matrix_mul_vec_eq H 0 := by
    by_cases h : H - 2 = N' - 2
    · (simp only [permute_prime_index, sum_sq_norm_inner_matrix_mul_vec_eq, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [permute_prime_index, sum_sq_norm_inner_matrix_mul_vec_eq, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 1) (g.1.symm o) = exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 2) o := by
    intro o
    show ((exists_geometric_bound_of_generators N' 1 (g.1.symm o)).val : ℤ) = ((exists_geometric_bound_of_generators N' 2 o).val : ℤ)
    have := hc N' 1 o
    rw [e1] at this
    rw [show exists_geometric_bound_of_generators N' 1 (g.1.symm o) = prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators N' 1) o from rfl, this]
    rfl
  have h2 : ∀ o, exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 2) (g.1.symm o) = exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 1) o := by
    intro o
    show ((exists_geometric_bound_of_generators N' 2 (g.1.symm o)).val : ℤ) = ((exists_geometric_bound_of_generators N' 1 o).val : ℤ)
    have := hc N' 2 o
    rw [e2] at this
    rw [show exists_geometric_bound_of_generators N' 2 (g.1.symm o) = prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators N' 2) o from rfl, this]
    rfl
  have h0 : ∀ o, exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators H 0) (g.1.symm o) = exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators H 0) o := by
    intro o
    show ((exists_geometric_bound_of_generators H 0 (g.1.symm o)).val : ℤ) = ((exists_geometric_bound_of_generators H 0 o).val : ℤ)
    have := hc H 0 o
    rw [e0] at this
    rw [show exists_geometric_bound_of_generators H 0 (g.1.symm o) = prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators H 0) o from rfl, this]
    rfl
  refine ⟨g, ?_, ?_⟩
  · funext o
    simp only [prime_power_lift_condition_reindex, Function.comp, integer_observable, integer_coordinate_1]
    rw [h0, h1]
    ring
  · funext o
    simp only [prime_power_lift_condition_reindex, Function.comp, integer_coordinate_1]
    rw [h1, h2]
    ring

theorem derivation_residue_error_estimate {H N' m : ℕ} [NeZero m] (hH : 2 ≤ H) (hN : 2 ≤ N') (hm : 1 ≤ m) (hmN : m ≤ N') :
    ∃ E₁ E₂ : characteristic_locus → ZMod m, siegel_uniformization_1 (exi_114 E₁ E₂) ∧ Indep E₂ (exi_114 (integer_observable H N') E₁) ∧
      thi_100 (fun o => E₁ o ≠ derivation_residue_set m (integer_observable H N') o) ≤ 2 * m / N' ∧
      thi_100 (fun o => E₂ o ≠ derivation_residue_set m (integer_coordinate_1 N') o) ≤ 2 * m / N' := by
  classical
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have : NeZero (H * N') := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have lie_103 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hHN : (m : ℝ) / ((H * N' : ℕ) : ℝ) ≤ 2 * m / N' := by
    rw [Nat.cast_mul]
    have hle_101 : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    rw [div_le_div_iff₀ (by positivity) lie_103]
    have h1 := mul_le_mul_of_nonneg_left hle_101 (mul_nonneg hm0 lie_103.le)
    nlinarith
  have hNN : (m : ℝ) / N' ≤ 2 * m / N' := by
    rw [div_le_div_iff_of_pos_right lie_103]
    linarith
  set W : characteristic_locus → ZMod H × ZMod N' := exi_114 (exists_geometric_bound_of_generators H 0) (exists_geometric_bound_of_generators N' 1) with h_loc_14994
  let h_loc_19199 : ZMod H × ZMod N' → ℤ := fun w => (w.1.val : ℤ) + (H : ℤ) * (w.2.val : ℤ)
  have hUW : integer_observable H N' = fun o => h_loc_19199 (W o) := rfl
  have hW : DependsOn W ((({sum_sq_norm_inner_matrix_mul_vec_eq H 0} ∪ {sum_sq_norm_inner_matrix_mul_vec_eq N' 1} : Finset prime_measure_index)) : Set prime_measure_index) :=
    FiniteMeasureModels.depends_on_pair_union (ResidueSums.depends_on_single_prime_index H 0) (ResidueSums.depends_on_single_prime_index N' 1)
  have h_loc_22503 : DependsOn (integer_observable H N') ((({sum_sq_norm_inner_matrix_mul_vec_eq H 0} ∪ {sum_sq_norm_inner_matrix_mul_vec_eq N' 1} : Finset prime_measure_index)) : Set prime_measure_index) := by
    rw [hUW]
    exact FiniteMeasureModels.depends_on_of_observable hW (FiniteMeasureModels.observable_relation_comp_1 W h_loc_19199)
  set V : characteristic_locus → ZMod m := derivation_residue_set m (integer_observable H N') with h_arg_13208
  have h_loc_20360 : DependsOn V ((({sum_sq_norm_inner_matrix_mul_vec_eq H 0} ∪ {sum_sq_norm_inner_matrix_mul_vec_eq N' 1} : Finset prime_measure_index)) : Set prime_measure_index) :=
    FiniteMeasureModels.depends_on_of_observable h_loc_22503 (FiniteMeasureModels.observable_relation_comp_1 (integer_observable H N') (fun z : ℤ => (z : ZMod m)))
  have h_loc_11553 : Loc V := ⟨_, h_loc_20360⟩
  obtain ⟨X, hX, h_le_5808⟩ := exists_uniform_integer_observable hH hN (H := H) (N' := N')
  have h_loc_8274 : Indep X (fun _ => ()) := ResidueSums.indep_const_of_loc hX.1
  obtain ⟨E₀, h_loc_16118, h_arg_2345, h_loc_11073⟩ := ResidueSums.exists_subquotient_order_hom (m := m) (le_trans hmN (Nat.le_mul_of_pos_left N' (by omega))) hX h_loc_8274
  have h_loc_2678 : thi_100 (fun o => E₀ o ≠ V o) ≤ 2 * m / N' := by
    refine le_trans (le_of_eq (ResidueSums.frame_matrix_congr fun o => ?_)) (le_trans h_loc_11073 hHN)
    have : V o = (((X o).val : ℕ) : ZMod m) := by
      rw [h_arg_13208]
      simp only [derivation_residue_set]
      rw [← h_le_5808]
      simp only [exists_uniform_adjoint_residual_bound, Int.cast_natCast]
    rw [this]
  obtain ⟨E₁, U₁, hU₁, h_loc_9427, -, h_arg_14635, h_arg_8487⟩ :=
    ResidueSums.exists_disjoint_independent_frame (Z := fun _ : characteristic_locus => ()) h_loc_11553 h_loc_16118 h_arg_2345 ({sum_sq_norm_inner_matrix_mul_vec_eq N' 2} : Finset prime_measure_index)
  have hconst : DependsOn (fun _ : characteristic_locus => ()) (((∅ : Finset prime_measure_index)) : Set prime_measure_index) := fun _ _ _ => rfl
  have h_loc_14624 : DependsOn E₁ (((∅ ∪ ({sum_sq_norm_inner_matrix_mul_vec_eq H 0} ∪ {sum_sq_norm_inner_matrix_mul_vec_eq N' 1}) ∪ U₁ : Finset prime_measure_index)) : Set prime_measure_index) :=
    FiniteMeasureModels.depends_on_of_observable
      (FiniteMeasureModels.depends_on_pair_union (FiniteMeasureModels.depends_on_pair_union hconst h_loc_20360) (FiniteMeasureModels.finite_coordinate_projection_depends_on U₁))
      h_arg_8487
  have h_loc_20359 : DependsOn (exi_114 (exi_114 (integer_observable H N') E₁) (exists_geometric_bound_of_generators N' 1))
      ((((({sum_sq_norm_inner_matrix_mul_vec_eq H 0} ∪ {sum_sq_norm_inner_matrix_mul_vec_eq N' 1}) ∪ (∅ ∪ ({sum_sq_norm_inner_matrix_mul_vec_eq H 0} ∪ {sum_sq_norm_inner_matrix_mul_vec_eq N' 1}) ∪ U₁)) ∪ {sum_sq_norm_inner_matrix_mul_vec_eq N' 1} : Finset prime_measure_index)) : Set prime_measure_index) :=
    FiniteMeasureModels.depends_on_pair_union (FiniteMeasureModels.depends_on_pair_union h_loc_22503 h_loc_14624) (ResidueSums.depends_on_single_prime_index N' 1)
  have h_le_6587 : sum_sq_norm_inner_matrix_mul_vec_eq N' 2 ≠ sum_sq_norm_inner_matrix_mul_vec_eq H 0 := by
    intro h; have := congrArg Prod.snd h; simp [sum_sq_norm_inner_matrix_mul_vec_eq] at this
  have h21 : sum_sq_norm_inner_matrix_mul_vec_eq N' 2 ≠ sum_sq_norm_inner_matrix_mul_vec_eq N' 1 := by
    intro h; have := congrArg Prod.snd h; simp [sum_sq_norm_inner_matrix_mul_vec_eq] at this
  have h2U : sum_sq_norm_inner_matrix_mul_vec_eq N' 2 ∉ U₁ := Finset.disjoint_left.1 hU₁ (Finset.mem_singleton_self _)
  have hdis : Disjoint ({sum_sq_norm_inner_matrix_mul_vec_eq N' 2} : Finset prime_measure_index)
      ((({sum_sq_norm_inner_matrix_mul_vec_eq H 0} ∪ {sum_sq_norm_inner_matrix_mul_vec_eq N' 1}) ∪ (∅ ∪ ({sum_sq_norm_inner_matrix_mul_vec_eq H 0} ∪ {sum_sq_norm_inner_matrix_mul_vec_eq N' 1}) ∪ U₁)) ∪ {sum_sq_norm_inner_matrix_mul_vec_eq N' 1}) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, not_or]
    exact ⟨⟨⟨h_le_6587, h21⟩, ⟨h_le_6587, h21⟩, h2U⟩, h21⟩
  have hind : Indep (exists_geometric_bound_of_generators N' 2) (exi_114 (exi_114 (integer_observable H N') E₁) (exists_geometric_bound_of_generators N' 1)) :=
    indep_of_disjoint_supports (ResidueSums.depends_on_single_prime_index N' 2) h_loc_20359 hdis
  obtain ⟨E', hle_121, h_loc_13117, h_loc_20721⟩ := ResidueSums.exists_subquotient_order_hom (m := m) hmN (ResidueSums.uniformization_of_modulus_ge_two hN 2) hind
  obtain ⟨h_loc_7787, h_arg_126⟩ := Indep.finite_polynomial_system_estimate hle_121 h_loc_13117 (fun z => Equiv.subRight (((z.2.val : ℕ)) : ZMod m))
  refine ⟨E₁, _, uniform_pair_iff.2 ⟨h_loc_9427, h_loc_7787, (ResidueSums.indep_of_observable_relation h_arg_126 (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)).symm.mono
    (FiniteMeasureModels.coordinate_pair_relation _ _) (FiniteMeasureModels.random_variable_relation_refl _)⟩,
    ResidueSums.indep_of_observable_relation h_arg_126 (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _), le_trans h_arg_14635 h_loc_2678, ?_⟩
  refine le_trans (ResidueSums.event_functional_mono fun o h => ?_) (le_trans h_loc_20721 hNN)
  intro h'
  apply h
  simp only [Equiv.subRight_apply, derivation_residue_set, integer_coordinate_1, exists_uniform_adjoint_residual_bound, h']
  push_cast
  rfl

end com_125
