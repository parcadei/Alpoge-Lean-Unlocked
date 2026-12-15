import P.ContDiffAtComplexLinearApply_M73811
import P.ExistsPrimitiveResidueMultiple_M13732
import P.ExistsIntegralCommutatorExpansion_M21339

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Finset
variable {n : ℕ} {L : IntegralLieBracket n} {y b v : Fin n → ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

theorem mem_positive_subspace_iff : b ∈ Lie.pp L y ↔ subset_polynomial L y b := by
  rw [adjoint_condition_iff, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
theorem CommutingAdjointFamily_1.commuting_adjoint_family_reindex {κ : Type} [Fintype κ] (o : CommutingAdjointFamily_1 L y e) (σ : κ ≃ ι) : CommutingAdjointFamily_1 L y (e ∘ σ) :=
  ⟨fun i j => ⟨(o.adjoint_commutator_estimate _ _).1, fun d => (o.adjoint_commutator_estimate _ _).2 (σ.injective.ne d)⟩, fun i => by
    have := o.com_108 (σ i)
    rwa [← σ.sum_comp] at this, fun i => o.sl2 _⟩
theorem finite_place_sum_single [DecidableEq ι] (i : ι) : finite_place_sum L y e (Pi.single i 1) = siegel_lattice_integrality L y (e i) := by
  rw [finite_place_sum, sum_eq_single i (fun j _ d => by rw [Pi.single_eq_of_ne d, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
variable (h : y ∈ homogeneous_system_of_integral_extension L) (o : CommutingAdjointFamily_1 L y e)
include h o
theorem CommutingAdjointFamily_1.reflection_negates_vector (i : ι) : ad L ℝ (siegel_lattice_integrality L y (e i)) *ᵥ affine_map_intertwines L y *ᵥ e i = -(affine_map_intertwines L y *ᵥ e i) :=
  ((subset_polynomial_of_lattice_integrality h _).isolate_weight_component h ((o.box_divisibility_of_separation i).trans (one_smul ℝ _).symm)).trans (neg_one_smul _ _)
theorem CommutingAdjointFamily_1.ad_basis_transform_zero {i j : ι} (d : i ≠ j) : ad L ℝ (siegel_lattice_integrality L y (e i)) *ᵥ affine_map_intertwines L y *ᵥ e j = 0 :=
  ((subset_polynomial_of_lattice_integrality h _).isolate_weight_component h ((o.is_term_grouped_coefficients d).trans (zero_smul ℝ _).symm)).trans (by rw [neg_zero, zero_smul])
theorem CommutingAdjointFamily_1.adjoint_basis_sub_projection (i : ι) : ad L ℝ (siegel_lattice_integrality L y (e i)) *ᵥ y = e i - affine_map_intertwines L y *ᵥ e i := by
  classical
  have := o.lie_residual_commutes h (Pi.single i 1)
  rw [finite_place_sum_single, zero_smul, frame_residual, mulVec_sub, sub_eq_zero, mulVec_sum] at this
  rw [this, sum_eq_single i (fun j _ d => by rw [mulVec_add, o.is_term_grouped_coefficients d.symm, o.ad_basis_transform_zero h d.symm, add_zero]) (by simp),
    mulVec_add, o.box_divisibility_of_separation, o.reflection_negates_vector h, sub_eq_add_neg]
theorem CommutingAdjointFamily_1.twice_eigenvalue_is_integer {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) {m : ℝ} (k : ad L ℝ (finite_place_sum L y e ε) *ᵥ v = m • v) (d : v ≠ 0) :
    ∃ z : ℤ, 2 * m = z := by
  classical
  let u : ι → Fin n → ℝ := fun i => if ε i = 1 then e i else affine_map_intertwines L y *ᵥ e i
  let w : ι → Fin n → ℝ := fun i => if ε i = 1 then affine_map_intertwines L y *ᵥ e i else e i
  have analytic_comparison_of_trace := disjoint_filter_filter_not univ univ fun i => ε i = 1
  refine (weight_bound_and_integrality (L := L) (e := ∑ i, u i) (f := ∑ i, w i) (k := -(2 : ℝ)⁻¹ • finite_place_sum L y e ε) ?_ ?_ ?_ ?_ ?_ d ?_).2.1
  · rw [ad_sum_mul_vec_sum fun i j d => ?_, finite_place_sum, smul_sum]
    · refine sum_congr rfl fun i _ => ?_
      simp only [u, w, siegel_lattice_integrality]
      split_ifs with a
      · rw [a]; module
      · rw [(t i).resolve_left a, ad_mul_vec_eq_neg_swap]; module
    · simp only [u, w]
      split_ifs
      exacts [(o.adjoint_commutator_estimate i j).2 d, (o.adjoint_commutator_estimate i j).1, by rw [← (parabolic_lie_automorphism_affine h.1).exists_integral_commutator_expansion, (o.adjoint_commutator_estimate i j).1, mulVec_zero],
        by rw [ad_mul_vec_eq_neg_swap, (o.adjoint_commutator_estimate j i).2 d.symm, neg_zero]]
  · rw [ad_smul_of_comm_ring, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w]
    split_ifs with a
    · rw [o.weighted_product_bound h, a]; module
    · rw [o.weighted_transform_of_iteration, (t i).resolve_left a]; module
  · rw [sum_ite, add_comm]; exact o.aeval_zero_of_universal_vanishing h _ _ analytic_comparison_of_trace.symm
  · rw [ad_smul_of_comm_ring, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u]
    split_ifs with a
    · rw [o.weighted_transform_of_iteration, a]; module
    · rw [o.weighted_product_bound h, (t i).resolve_left a]; module
  · rw [sum_ite]; exact o.aeval_zero_of_universal_vanishing h _ _ analytic_comparison_of_trace
  · rw [ad_smul_of_comm_ring, smul_mulVec, k]; module
theorem CommutingAdjointFamily_1.adjoint_quartic_relation {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) : ad L ℝ (finite_place_sum L y e ε) * (ad L ℝ (finite_place_sum L y e ε) ^ 2 - 1) *
    ((4 : ℝ) • ad L ℝ (finite_place_sum L y e ε) ^ 2 - 1) = 0 := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) ((finite_place_sum_mem (e := e) h ε).sym h)
  have := c.ext (id * (id ^ 2 - 1) * ((4 : ℝ) • id ^ 2 - 1)) 0 fun m q => by
    obtain ⟨v, d, k⟩ := c.isolate_weight_component m q
    have t' : ∀ i, |ε i| ≤ 1 := fun i => by rcases t i with a | a <;> simp [a]
    obtain ⟨z, hz⟩ := o.twice_eigenvalue_is_integer h t k d
    have map_zeta_ratio_inv_action : z ≤ 2 := by exact_mod_cast (by linarith [o.le h ε zero_le_one t' k d] : (z : ℝ) ≤ 2)
    have determinant_product_equations_of_fintype : -2 ≤ z := by exact_mod_cast (by linarith [o.finrank_le_sum_local_contributions h ε zero_le_one t' k d] : -2 ≤ (z : ℝ))
    show m * (m ^ 2 - 1) * (4 * m ^ 2 - 1) = 0
    rw [show m = z / 2 by linarith]
    interval_cases z <;> norm_num
  simpa only [map_mul, map_sub, map_pow, map_smul, map_one, map_zero, c.id] using this
omit h o

theorem dehomogenization_coefficient_spec : Lie.dehomogenization_coeff_spec_1 := by
  intro n L y h b hb
  have p := mem_positive_subspace_iff.1 hb
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  obtain ⟨T, t1, o, t2⟩ := spec h p c
  replace o := o.commuting_adjoint_family_reindex T.equivFin.symm
  rw [← T.equivFin.symm.sum_comp] at t2
  have matrix_submodule_bound_combined := fun a => t1 _ (T.equivFin.symm a).2
  generalize hτ : (fun a => (T.equivFin.symm a).1) = τ
  replace hτ := congrFun hτ
  simp only [Function.comp_def, hτ] at o t2 matrix_submodule_bound_combined
  have he := fun a => c.mul_vec_projection_eq_smul (τ a) y
  refine ⟨_, τ, fun a => siegel_lattice_integrality L y (c.E (τ a) *ᵥ y), ⟨t2, fun a => ⟨(matrix_submodule_bound_combined a).1, fun z => (matrix_submodule_bound_combined a).2 ?_, mem_positive_subspace_iff.2 (subset_polynomial_of_lattice_integrality h _), ?_⟩,
    fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ⟨fun m a => ?_, fun m => ⟨hb, ?_⟩⟩, fun U s hU m a => ?_⟩
  · rw [← o.box_divisibility_of_separation a, z, ad_zero_2, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.adjoint_basis_sub_projection h, mulVec_sub, o.box_divisibility_of_separation, o.reflection_negates_vector h, mulVec_sub, mulVec_neg, o.box_divisibility_of_separation,
      o.reflection_negates_vector h, neg_neg]
  · have := o.transfer_derivation_bounds h (Pi.single a 1) (Pi.single a' 1)
    rwa [finite_place_sum_single, finite_place_sum_single] at this
  · rw [Lie.exists_integral_commutator_expansion, Lie.exists_integral_commutator_expansion, o.adjoint_basis_sub_projection h, mulVec_sub, o.is_term_grouped_coefficients d, o.ad_basis_transform_zero h d, sub_self]
  · have := o.adjoint_quartic_relation h (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [finite_place_sum, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := eigenvalue_pos_of_pos_def (fiber_matrix_pos_def h) m.2 (a := 1 - τ a * τ a) (by
      rw [sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, sub_smul, one_smul]) (matrix_submodule_bound_combined a).2
    nlinarith [(matrix_submodule_bound_combined a).1]
  · have := c.pos (1 - id ^ 2) fun a q => by
      obtain ⟨v, d, k⟩ := c.isolate_weight_component a q
      replace k := (congrArg (ad L ℝ · *ᵥ v) t2).symm.trans k
      have n1 : ‖τ‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => (abs_of_pos (matrix_submodule_bound_combined i).1).trans_lt (m i)
      have shifted_commutator_sandwich_eq_zero := o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      have mul_106 := o.finrank_le_sum_local_contributions h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      show 0 < 1 - a ^ 2
      nlinarith
    rwa [map_sub, map_one, map_pow, c.id] at this
  · have cm : c.E (τ a) * ad L ℝ b = ad L ℝ b * c.E (τ a) := by
      have := (Commute.all (fun x => by classical exact if x = τ a then (1 : ℝ) else 0) id).map c.F
      rwa [c.id] at this
    have e1 : c.E (τ a) *ᵥ y ∈ U := by
      rw [← U.smul_mem_iff (matrix_submodule_bound_combined a).1.ne', ← he, mulVec_mulVec, ← cm, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap]
      exact c.trace_span_of_paired_scalars (s b m) _ _ (neg_mem (hU b m))
    refine U.smul_mem _ (s _ e1 _ ?_)
    rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem e1 (U.smul_mem _ (hU _ (hU _ e1)))

end finite_scale_index.L
