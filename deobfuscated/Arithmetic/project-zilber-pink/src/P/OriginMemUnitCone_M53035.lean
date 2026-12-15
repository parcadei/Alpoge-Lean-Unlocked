module

public import P.EventuallyUniformGaloisEstimate_M87586
public import P.Local_M53721

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace ThetaMeasureMatrices
open int_102 int_102.Sub

section Closed
variable {T : Closed_1} {ρ : Type} [Fintype ρ]

theorem gradient_mem_of_mem (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.homogeneous_gradient_estimate v ∈ T.C ρ :=
  T.matrix_mem_1 _ U h
theorem origin_mem_unit_cone_1 : T.o ∈ T.C Unit := by
  simpa only [Closed_1.pow_unit_1] using Closed_1.origin_mem_unit_cone_1 (T := T) (ι := Unit)
theorem gradient_estimate_of_mem_span (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (U.homogeneous_gradient_estimate v) = (T.exists_uniform_valuation_bound_of_is_algebraic t U).homogeneous_gradient_estimate v :=
  Closed_1.map_end_pow_apply t _ h
theorem matrix_image_join_relation {P P' V : T.Sub ρ} (hP : T.PrincipalPartBasis P) (hP' : T.PrincipalPartBasis P') (hV : V ∈ T.C ρ)
    (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (theta_pos_1 : 0 ≤ ϑ) : T.rel P' (T.exists_group_factorization ϑ (P ⊔ V)) =
      T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ P') (P ⊔ (T.exists_uniform_valuation_bound_of_is_algebraic φ V ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (φ + ϑ) (T.o.pow ρ))) := by
  have ho := Closed_1.origin_mem_unit_cone_1 (T := T) (ι := ρ)
  have h_loc_4065 := (T.C ρ).sup_mem hP.1 hV
  rw [Closed_1.exists_group_factorization, ← Closed_1.rel_transform_eq φ hP'.1 ((T.C ρ).sup_mem h_loc_4065 (T.iterate_mem_ratio_closure ϑ _ ho)),
    Closed_1.transform_sup φ h_loc_4065 (T.iterate_mem_ratio_closure ϑ _ ho), Closed_1.transform_sup φ hP.1 hV, ← Closed_1.matrix_pow_prod_add_single φ ϑ ho,
    sup_assoc]
  refine T.rel_eq_of_inf_eq ?_
  rw [← hP.2.2 φ hφ, inf_comm P, inf_sup_assoc_of_le P (sup_le ((Closed_1.transform_le_transform_iff φ hV ho).2 hVo)
    (Closed_1.span_power_bound_antitone_1 (by linarith) ho)), ← inf_assoc,
    inf_eq_left.2 ((Closed_1.transform_le_transform_iff φ hP'.1 ho).2 hP'.2.1)]
def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * ((i : ℕ) + 1)) (V i)) ⊔
    T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * (n + 1)) (T.o.pow ρ)

theorem filtered_submodule_estimate {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.PrincipalPartBasis (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ)
    (h_loc_17346 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (theta_pos_1 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.exists_group_factorization ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho := Closed_1.origin_mem_unit_cone_1 (T := T) (ι := ρ)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → T.Sub ρ, F = fun k =>
      low (P 0) V ϑ ⊔ (Finset.range k).sup fun j => T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * ((j : ℝ) + 1)) (P (j + 1)) := ⟨_, rfl⟩
  have hFs : ∀ k, F (k + 1) = F k ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * ((k : ℝ) + 1)) (P (k + 1)) := fun k => by
    simp only [hF, Finset.range_add_one, Finset.sup_insert]
    ac_rfl
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => by rw [hFs]; exact le_sup_left
  have h0 : F 0 = low (P 0) V ϑ := by simp [hF]
  have hlast : F n ≤ B ⊔ low (P 0) V ϑ := by
    rw [hF]
    exact sup_le le_sup_right (Finset.sup_le fun j hj =>
      le_sup_of_le_left (by exact_mod_cast hB (j + 1) (Finset.mem_range.1 hj)))
  have h_loc_5629 : ∀ i : Fin n, T.rel (P (i + 1)) (T.exists_group_factorization ϑ (P i ⊔ V i)) ≤ T.rel (F (i + 1)) (F i) := by
    intro i
    have hi : (i : ℕ) < n := i.2
    have hφ : 0 ≤ ϑ * (((i : ℕ) : ℝ) + 1) := mul_nonneg theta_pos_1 (by positivity)
    have combine_arithmetic_bounds : (((i : ℕ) : ℝ) + 1) ≤ n := by exact_mod_cast hi
    rw [matrix_image_join_relation (hP i) (hP (i + 1)) (hV i) ((h_loc_17346 i).trans (hP _).2.1) hφ theta_pos_1, hFs,
      sup_comm (F _), T.rel_sup_right_1]
    refine T.rel_antitone_right_1 _ ?_
    rw [hF]
    simp only [low]
    refine sup_le (sup_le (sup_le ?_ (Finset.sup_le fun j _ => ?_)) ?_)
      (Finset.sup_le fun j hj => ?_)
    · exact le_sup_of_le_left (mono 0 i (Nat.zero_le _) hi.le)
    · rcases lt_trichotomy (j : ℕ) i with h | h | h
      · refine le_sup_of_le_left ((T.ackermann_iterate_bound _ (mul_nonneg theta_pos_1 (by positivity)) _ (hV j)).trans
          ((h_loc_17346 j).trans (mono _ _ (by omega) hi.le)))
      · obtain rfl : j = i := Fin.ext h
        exact le_sup_of_le_right le_sup_left
      · have hji : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        refine le_sup_of_le_right (le_sup_of_le_right
          (((Closed_1.transform_le_transform_iff _ (hV j) ho).2 ((h_loc_17346 j).trans (hP _).2.1)).trans
            (Closed_1.span_power_bound_antitone_1 ?_ ho)))
        nlinarith
    · exact le_sup_of_le_right (le_sup_of_le_right (Closed_1.span_power_bound_antitone_1 (by nlinarith) ho))
    · have hj' := Finset.mem_range.1 hj
      exact le_sup_of_le_left ((T.ackermann_iterate_bound _ (mul_nonneg theta_pos_1 (by positivity)) _ (hP _).1).trans
        (mono _ _ (by omega) hi.le))
  refine (Finset.sum_le_sum fun i _ => h_loc_5629 i).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (F (i + 1)) (F i)) n, sum_rel_eq_rel_of_monotone _ hmono n, h0,
    ← T.rel_sup_right_1 B]
  exact T.rel_monotone_left hlast _
theorem gradient_norm_comparison {M : Fin_101.{0} ℚ} (b : PureSubobjectMap M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.disjoint_average_norm_dist_bounds U).homogeneous_gradient_estimate v ≤ b.disjoint_average_norm_dist_bounds (U.homogeneous_gradient_estimate fun j => (v j : ℚ)) :=
  b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : Full_1} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local_1 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ]

theorem jacobian_eq_det {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) :
    Z.J s = differentiable_at_jacobian_det s.v (fun i => Z.F (s.x i)) s.β :=
  ((theta_functional_eq Z.F s).symm.trans (Z.rep.deg s hs)).symm
include hℓ in
theorem exists_submodule_of_normalized_gap_basis {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-a) (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (theta_subobject s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (is_unit_of_specialized_block_matrix s.v fun i => D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (D.R.U (s.x i))) =
      ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → D.R.T.Sub ρ,
      A = fun a => D.prime_measure_data_1.disjoint_average_norm_dist_bounds (theta_subobject s.v (fun i => Z.F (s.x i)) s.β a) := ⟨_, rfl⟩
  have pure : ∀ a, D.R.T.PrincipalPartBasis (A a) := fun a => by rw [hA]; exact (D.prime_measure_data_1.pure _).1
  have anti : Antitone A := fun a a' h => by
    rw [hA]; exact D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone (theta_subobject_antitone _ _ _ h)
  have rk : ∀ b, D.R.T.exi_111 (A b) - (if b < 0 then (Fintype.card ρ : ℝ) else 0) =
      weighted_matrix_bound_1 s.v (fun i => Z.F (s.x i)) s.β b := fun b => by
    rw [ThetaMeasureMatrices.filtration_step_difference, hA, (D.prime_measure_data_1.pure _).2]
  have int : Integrable fun b => D.R.T.exi_111 (A b) - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
    simpa only [rk] using integrable_weighted_coordinates Z.rep.mass hs.2 (fun i => Z.F (s.x i)) s.β
  obtain ⟨n, hn, sup, compact_chart_density_gluing⟩ := Closed_1.exists_shifted_subobject_family pure anti int
  have twice_const_le : n ∈ D.R.T.C ρ := D.R.T.matrix_card_le ρ hn
  refine ⟨n, fun a => by simpa only [hA] using sup.2.1 _ ⟨a, rfl⟩, ?_⟩
  have hU : ∀ i, D.R.U (s.x i) ∈ D.R.T.C Unit := fun i => D.R.mem _ (hs.1 i)
  have le : is_unit_of_specialized_block_matrix s.v (fun i => D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (D.R.U (s.x i))) ≤ n := by
    refine witt_lift_of_coordinate_congruence fun i => ?_
    have hx := hs.1 i
    have csup := D.R.local_pairing_abs_bound eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R) hx
    have mem : ∀ b, D.R.difference_eq_sum_self_pairings (s.x i) b ∈ D.R.T.C Unit := fun b => by
      rw [← D.step_bound_eq_pairing _ b hx]
      exact (D.prime_measure_data_1.pure _).1.1
    have hn' := D.R.T.iterate_mem_ratio_closure (s.β i) n twice_const_le
    have diagonal_exponent_le_add_one : (D.R.U (s.x i)).homogeneous_gradient_estimate (fun j => s.v j i) ≤ D.R.T.exists_uniform_valuation_bound_of_is_algebraic (s.β i) n := by
      refine map_le_iff_le_comap_2.2 ((csup.2.2 _ (D.R.T.subspace_correspondence_inf_matrix _ _ (hU i) _ hn')
        (Set.forall_mem_range.2 fun b => le_inf (csup.2.1 _ ⟨b, rfl⟩) (map_le_iff_le_comap_2.1 ?_))).trans
          inf_le_right)
      change (D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-b) (D.R.difference_eq_sum_self_pairings (s.x i) b)).homogeneous_gradient_estimate (fun j => s.v j i) ≤ _
      have col : (D.R.difference_eq_sum_self_pairings (s.x i) b).homogeneous_gradient_estimate (fun j => s.v j i) ≤ A (b + s.β i) := by
        rw [← D.step_bound_eq_pairing _ b hx, hA]
        refine (gradient_norm_comparison D.prime_measure_data_1 _ _).trans (D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone ?_)
        simpa only [add_sub_cancel_right] using
          gradient_le_theta_subobject s.v (fun i => Z.F (s.x i)) s.β (b + s.β i) i
      rw [← gradient_estimate_of_mem_span (-b) _ (mem b)]
      refine ((Closed_1.transform_le_transform_iff _ (gradient_mem_of_mem _ (mem b)) (pure _).1).2 col).trans ?_
      rw [show -b = s.β i + -(b + s.β i) by ring, Closed_1.matrix_pow_prod_add_single _ _ (pure _).1]
      exact (Closed_1.transform_le_transform_iff _ (D.R.T.iterate_mem_ratio_closure _ _ (pure _).1) twice_const_le).2 (sup.2.1 _ ⟨_, rfl⟩)
    have exists_uniform_model_threshold := (Closed_1.transform_le_transform_iff (-s.β i) (gradient_mem_of_mem _ (hU i)) hn').2 diagonal_exponent_le_add_one
    rw [← Closed_1.matrix_pow_prod_add_single _ _ twice_const_le, neg_add_cancel, Closed_1.zero_stage_eq_self twice_const_le] at exists_uniform_model_threshold
    exact (gradient_estimate_of_mem_span _ _ (hU i)).ge.trans exists_uniform_model_threshold
  have hlo_136 : is_unit_of_specialized_block_matrix s.v (fun i => D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (D.R.U (s.x i))) ∈ D.R.T.L ρ :=
    D.R.T.toCommensurableSublatticeFamily.matrix_image_mem (row_condition_of_integer_matrix_condition hs.2) fun i => Closed_1.transform_mem_of_mem _ (D.R.first_component_mem_matrix_space (hs.1 i))
  have hvol : D.R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = Z.J s := by
    rw [compact_chart_density_gluing, jacobian_eq_det hs, differentiable_at_jacobian_det]
    exact integral_congr_ae (Filter.Eventually.of_forall rk)
  have fin : D.R.T.rel n (is_unit_of_specialized_block_matrix s.v fun i => D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (D.R.U (s.x i))) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(D.R.T.fin n hn).1, (D.R.T.fin _ hlo_136).2⟩)
      (D.R.T.rel_triangle_1 _ _ _)
  have e := Closed_1.chart_density_sub hn hlo_136
  rw [Closed_1.exists_common_coordinate_indexing, D.R.T.ree_100 le, ENNReal.toReal_zero, sub_zero, hvol, D.R.value s hs] at e
  rw [← e, ENNReal.ofReal_toReal fin]
end ThetaMeasureMatrices
end Ari_102
