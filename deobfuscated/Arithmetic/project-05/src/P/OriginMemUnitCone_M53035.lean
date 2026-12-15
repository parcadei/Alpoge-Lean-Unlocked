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

theorem gradient_mem_of_mem (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.homogeneous_gradient_estimate v ∈ T.C ρ := T.matrix_mem_1 _ U h

theorem origin_mem_unit_cone_1 : T.o ∈ T.C Unit := by
  have h : T.o.pow Unit ∈ T.C Unit := Closed_1.origin_mem_unit_cone_1
  rwa [pow_unit_1] at h

theorem gradient_estimate_of_mem_span (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (U.homogeneous_gradient_estimate v) = (T.exists_uniform_valuation_bound_of_is_algebraic t U).homogeneous_gradient_estimate v := Closed_1.map_end_pow_apply t _ h

theorem matrix_image_join_relation {P P' V : T.Sub ρ} (hP : T.PrincipalPartBasis P) (hP' : T.PrincipalPartBasis P') (hV : V ∈ T.C ρ) (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (theta_pos_1 : 0 ≤ ϑ) : T.rel P' (T.exists_group_factorization ϑ (P ⊔ V)) =
      T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ P') (P ⊔ (T.exists_uniform_valuation_bound_of_is_algebraic φ V ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (φ + ϑ) (T.o.pow ρ))) := by
  have ho : T.o.pow ρ ∈ T.C ρ := Closed_1.origin_mem_unit_cone_1
  have h_loc_12890 := T.iterate_mem_ratio_closure ϑ _ ho
  have h_loc_4065 : P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX : T.exists_uniform_valuation_bound_of_is_algebraic φ V ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (φ + ϑ) (T.o.pow ρ) ≤ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ρ) :=
    sup_le ((Closed_1.transform_le_transform_iff φ hV ho).2 hVo) (Closed_1.span_power_bound_antitone_1 (by linarith) ho)
  have e : (P ⊔ (T.exists_uniform_valuation_bound_of_is_algebraic φ V ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (φ + ϑ) (T.o.pow ρ))) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ρ) = T.exists_uniform_valuation_bound_of_is_algebraic φ (T.exists_group_factorization ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, Closed_1.exists_group_factorization, Closed_1.transform_sup φ h_loc_4065 h_loc_12890,
      Closed_1.transform_sup φ hP.1 hV, Closed_1.matrix_pow_prod_add_single φ ϑ ho]
    ac_rfl
  have hle : T.exists_uniform_valuation_bound_of_is_algebraic φ P' ≤ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ρ) := (Closed_1.transform_le_transform_iff φ hP'.1 ho).2 hP'.2.1
  have h_mem_156 : T.exists_group_factorization ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem h_loc_4065 h_loc_12890
  rw [← Closed_1.rel_transform_eq φ hP'.1 h_mem_156, ← e]
  refine T.toRelativeSubmoduleMeasure.rel_eq_of_inf_eq ?_
  rw [inf_comm _ (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]

def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * ((i : ℕ) + 1)) (V i)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * (n + 1)) (T.o.pow ρ)

theorem filtered_submodule_estimate {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.PrincipalPartBasis (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ) (h_loc_17346 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (theta_pos_1 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.exists_group_factorization ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ T.C ρ := Closed_1.origin_mem_unit_cone_1
  have hVo : ∀ i, V i ≤ T.o.pow ρ := fun i => (h_loc_17346 i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A : ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k + 1)).sup fun i => T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * i) (P i)
  have hA : Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up : ∀ i : Fin n, A i ≤ P i ⊔ (T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * ((i : ℕ) + 1)) (V i) ⊔
      T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ)) := fun i => by
    have nonproportional_of_distinct_unit_residues : ∀ m : ℕ, (i : ℕ) < m → T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * (m + 1)) (T.o.pow ρ) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ) :=
      fun m hm => Closed_1.span_power_bound_antitone_1 (by
        have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (nonproportional_of_distinct_unit_residues n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.ackermann_iterate_bound _ (by positivity) _ (hV k)).trans ((h_loc_17346 k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((Closed_1.transform_le_transform_iff _ (hV k) ho).2 (hVo k)).trans (nonproportional_of_distinct_unit_residues k h)))
    · exact (T.ackermann_iterate_bound _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term : ∀ i : Fin n, T.rel (P (i + 1)) (T.exists_group_factorization ϑ (P i ⊔ V i)) ≤ T.rel (A (i + 1)) (A i) := fun i => by
    rw [matrix_image_join_relation (hP i) (hP (i + 1)) (hV i) (hVo i) (φ := ϑ * ((i : ℕ) + 1)) (by positivity) theta_pos_1]
    refine (T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ (up i)).trans (T.toRelativeSubmoduleMeasure.rel_monotone_left (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k : ℕ => T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * k) (P k)) (Finset.self_mem_range_succ (i + 1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i : Fin n, T.rel (A (i + 1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i + 1)) (A i)), sum_rel_eq_rel_of_monotone T.toRelativeSubmoduleMeasure hA]
    _ ≤ T.rel (N ⊔ B) N := (T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ le_sup_left).trans <| T.toRelativeSubmoduleMeasure.rel_monotone_left
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.toRelativeSubmoduleMeasure.rel_sup_left B N

theorem gradient_norm_comparison {M : Fin_101.{0} ℚ} (b : PureSubobjectMap M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.disjoint_average_norm_dist_bounds U).homogeneous_gradient_estimate v ≤ b.disjoint_average_norm_dist_bounds (U.homogeneous_gradient_estimate fun j => (v j : ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : Full_1} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local_1 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem jacobian_eq_det {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) : Z.J s = differentiable_at_jacobian_det s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (theta_functional_eq Z.F s)

include hℓ in
theorem exists_submodule_of_normalized_gap_basis {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-a) (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (theta_subobject s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (is_unit_of_specialized_block_matrix s.v fun i => D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have wed_100 : integer_matrix_condition_4 s.v := hs.2
  have hrk : (fun a => D.R.T.exi_111 (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (theta_subobject s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ : ℝ) else 0) = weighted_matrix_bound_1 s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [filtration_step_difference, (D.prime_measure_data_1.pure _).2]
  obtain ⟨B, h_loc_12207, hB, hvol⟩ := Closed_1.exists_shifted_subobject_family
    (A := fun a => D.prime_measure_data_1.disjoint_average_norm_dist_bounds (theta_subobject s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.prime_measure_data_1.pure _).1)
    (fun _ _ h => D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone (theta_subobject_antitone s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact integrable_weighted_coordinates Z.rep.mass wed_100 _ _)
  have height_linear_forms_le := fun a => hB.2.1 _ ⟨a, rfl⟩
  have h_loc_21316 : ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.first_component_mem_matrix_space (hs.1 i)
  have hn := D.R.T.toCommensurableSublatticeFamily.matrix_image_mem (row_condition_of_integer_matrix_condition wed_100) fun i => Closed_1.transform_mem_of_mem (-s.β i) (h_loc_21316 i)
  have hle : (is_unit_of_specialized_block_matrix s.v fun i => D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (D.R.U (s.x i))) ≤ B := witt_lift_of_coordinate_congruence fun i => by
    have hU := D.R.T.matrix_card_le _ (h_loc_21316 i)
    have hsup := D.R.local_pairing_abs_bound eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R) (hs.1 i)
    have hB' := D.R.T.iterate_mem_ratio_closure (s.β i) _ hB.1
    have h₁ : D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.exists_uniform_valuation_bound_of_is_algebraic (s.β i) B).exi_108 (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.subspace_correspondence_inf_matrix _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (map_le_iff_le_comap_2.1 ?_)
      have hb := (D.prime_measure_data_1.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.prime_measure_data_1.pure (theta_subobject s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))).1.1
      have h₂ : (D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F (s.x i)).step a)).homogeneous_gradient_estimate (fun j => s.v j i) ≤
          D.prime_measure_data_1.disjoint_average_norm_dist_bounds (theta_subobject s.v (fun i => Z.F (s.x i)) s.β (a + s.β i)) := by
        refine (gradient_norm_comparison D.prime_measure_data_1 _ _).trans (D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone ?_)
        simpa only [add_sub_cancel_right] using gradient_le_theta_subobject s.v (fun i => Z.F (s.x i)) s.β (a + s.β i) i
      calc homogeneous_gradient_estimate (fun j => s.v j i) (D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-a) (D.R.difference_eq_sum_self_pairings (s.x i) a))
          = D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-a) ((D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F (s.x i)).step a)).homogeneous_gradient_estimate fun j => s.v j i) := by
            rw [gradient_estimate_of_mem_span _ _ hb, D.step_bound_eq_pairing _ _ (hs.1 i)]
        _ ≤ D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-a) (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (theta_subobject s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))) :=
            (Closed_1.transform_le_transform_iff _ (gradient_mem_of_mem _ hb) hS).2 h₂
        _ = D.R.T.exists_uniform_valuation_bound_of_is_algebraic (s.β i) (D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-(a + s.β i)) _) := by
            rw [← Closed_1.matrix_pow_prod_add_single _ _ hS]
            congr 1
            ring
        _ ≤ _ := (Closed_1.transform_le_transform_iff _ (D.R.T.iterate_mem_ratio_closure _ _ hS) hB.1).2 (height_linear_forms_le _)
    have h₃ : (D.R.U (s.x i)).homogeneous_gradient_estimate (fun j => s.v j i) ≤ D.R.T.exists_uniform_valuation_bound_of_is_algebraic (s.β i) B := map_le_iff_le_comap_2.2 (h₁.trans inf_le_right)
    rw [← gradient_estimate_of_mem_span _ _ hU]
    refine ((Closed_1.transform_le_transform_iff _ (gradient_mem_of_mem _ hU) hB').2 h₃).trans_eq ?_
    rw [← Closed_1.matrix_pow_prod_add_single _ _ hB.1, neg_add_cancel, Closed_1.zero_stage_eq_self hB.1]
  refine ⟨B, height_linear_forms_le, ?_⟩
  have hidx := Closed_1.chart_density_sub h_loc_12207 hn
  rw [Closed_1.exists_common_coordinate_indexing, D.R.T.ree_100 hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← differentiable_at_jacobian_det,
    ← jacobian_eq_det hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B h_loc_12207).1, (D.R.T.fin _ hn).2⟩) (D.R.T.toRelativeSubmoduleMeasure.rel_triangle_1 _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]

end ThetaMeasureMatrices
end Ari_102
