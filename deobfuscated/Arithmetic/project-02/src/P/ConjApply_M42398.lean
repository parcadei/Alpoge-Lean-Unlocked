import P.GradedCoefficientSystem_M40050
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

namespace FieldSum

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def conj (j : F ≃+* F) (a : Derivation ℤ F F) : Derivation ℤ F F :=
  Derivation.mk'
    { toFun := fun f => j (a (j.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by simp only [map_zsmul, RingHom.id_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

theorem conj_apply_1 (j : F ≃+* F) (a : Derivation ℤ F F) (f : F) : conj j a f = j (a (j.symm f)) := rfl

def conjugate_derivation (j : SemilinearFieldEquiv k F F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk'
    { toFun := fun f => j.σ (D (j.σ.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by
        have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
        simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, j.comm, RingEquiv.apply_symm_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

variable [IsCurveFunctionField k F]

theorem finrank_bound_transport_iff (hT : polynomial_extension_condition_11) (j : SemilinearFieldEquiv k F F) (P : Place_1 k F) (n : ℤ) (f : F) :
    (P.eventually_siegel_family_estimate j).finrank_le_sum_local_contributions n (j.σ f) ↔ P.finrank_le_sum_local_contributions n f := by
  unfold Place_1.finrank_le_sum_local_contributions
  rw [(hT k F F j P f).1, map_eq_zero_iff _ j.σ.injective]

theorem punctured_extension_map (hT : polynomial_extension_condition_11) (j : SemilinearFieldEquiv k F F) (P : Place_1 k F) (z f : F) (m : ℕ) :
    (P.eventually_siegel_family_estimate j).exists_extension_of_bounded_punctured (j.σ z) (j.σ f) m = j.σ (P.exists_extension_of_bounded_punctured z f m) := by
  induction m with
  | zero => simp only [Place_1.exists_extension_of_bounded_punctured, map_mul, map_zpow₀, (hT k F F j P f).1]
  | succ m ih =>
    simp only [Place_1.exists_extension_of_bounded_punctured, ih, map_div₀, map_sub, j.comm, (hT k F F j P _).2]

theorem expansion_coeff_map (hT : polynomial_extension_condition_11) (j : SemilinearFieldEquiv k F F) (P : Place_1 k F) (z f : F) (i : ℤ) :
    (P.eventually_siegel_family_estimate j).exists_nonzero_coeff_expansion (j.σ z) i (j.σ f) = j.τ (P.exists_nonzero_coeff_expansion z i f) := by
  unfold Place_1.exists_nonzero_coeff_expansion
  rw [(hT k F F j P f).1]
  split_ifs
  · simp
  · rw [punctured_extension_map hT, (hT k F F j P _).2]

end FieldSum

open FieldSum

theorem integral_matrix_field_property : integral_matrix_factorization := by
  intro hC _ hL hS k F _ _ _ _ X j d d' a h_diff_20 ha
  have hT := hC.intermediate_algebra_condition
  have h_ne_zero_828 := hC.algebraic_extension_condition_3
  obtain ⟨⟨D, N, hP⟩, h_loc_11950⟩ := hL k F X d a ha
  set a' := conj j.σ a with h_arg_2625
  have ha' : CompatibleReductionLift d' a' := fun c => by
    have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
    rw [h_arg_2625, conj_apply_1, hs, ha, j.comm, ← h_diff_20, RingEquiv.apply_symm_apply]
  have h_le_2821 : X.D (j.σ X.x) ≠ 0 ∧ ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := by
    have h1 : conjugate_derivation j X.D (j.σ X.x) = 1 := by
      simp [conjugate_derivation, X.hD]
    have h2 := hC.field_algebra_condition_10 k F (conjugate_derivation j X.D) X.D (j.σ X.x) h1
    have h3 : ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := fun w => by
      conv_lhs => rw [h2]
      simp [conjugate_derivation]
    refine ⟨fun h0 => ?_, h3⟩
    have := congrArg (fun D : Derivation k F F => D X.x) h2
    simp [h0, X.hD] at this
  obtain ⟨hD0, h_le_1648⟩ := h_le_2821
  set D' := D.image (Place_1.eventually_siegel_family_estimate j) with h_arg_4588
  set z' : Place_1 k F → F := fun P' => j.σ (P'.eventually_siegel_family_estimate j.symm).exists_bounded_homogeneous_reduction with h_loc_15669
  have hinj : Set.InjOn (Place_1.eventually_siegel_family_estimate j) (D : Set (Place_1 k F)) :=
    fun P _ Q _ h => (Place_1.place_map_bijective j).1 h
  have hP' : derivation_place_condition a' D' z' N := by
    refine ⟨fun P' h_arg_11880 => ?_, fun P' h_arg_11880 => ?_⟩
    · obtain ⟨P, h_loc_22298, rfl⟩ := Finset.mem_image.mp h_arg_11880
      simp only [h_loc_15669, Place_1.transport_place_symm, h_arg_2625, conj_apply_1, RingEquiv.symm_apply_apply]
      refine ⟨?_, (finrank_bound_transport_iff hT j P _ _).2 (hP.1 P h_loc_22298).2⟩
      rw [(hT k F F j P _).1]
      exact (hP.1 P h_loc_22298).1
    · set P₀ := P'.eventually_siegel_family_estimate j.symm with hP₀
      have h_loc_20174 : P₀ ∉ D := fun h => h_arg_11880 (Finset.mem_image.mpr ⟨P₀, h, Place_1.transport_symm_transport j P'⟩)
      have hw : P₀.valuation_pow_degree_le_of_total_degree_le (j.σ.symm P'.exists_bounded_homogeneous_reduction) = 1 := by
        rw [hP₀]
        exact (hT k F F j.symm P' P'.exists_bounded_homogeneous_reduction).1.trans (P'.rec_101 h_ne_zero_828)
      have hw0 : P₀.finrank_le_sum_local_contributions 0 (j.σ.symm P'.exists_bounded_homogeneous_reduction) := Or.inr (by rw [hw]; norm_num)
      have hA := ((h_loc_11950 P₀ P₀.exists_bounded_homogeneous_reduction (P₀.rec_101 h_ne_zero_828)).2.1 (hP.2 P₀ h_loc_20174) _).1 hw0
      have h := (finrank_bound_transport_iff hT j P₀ 0 _).2 hA
      rw [hP₀, Place_1.transport_symm_transport] at h
      exact h
  refine ⟨a', ha', fun q hq hq' => ?_⟩
  rw [hS k F X d' a' D' z' N ha' hP' _ hq', hS k F X d a D (fun P => P.exists_bounded_homogeneous_reduction) N ha hP q hq, map_sum,
    h_arg_4588, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [h_loc_15669, Place_1.transport_place_symm, h_arg_2625, conj_apply_1, RingEquiv.symm_apply_apply]
  rw [h_le_1648 P.exists_bounded_homogeneous_reduction, ← expansion_coeff_map hT j P]
  congr 1
  rw [map_mul, map_div₀, map_pow, mul_pow, mul_comm (X.D (j.σ X.x) ^ 2) (j.σ (X.D P.exists_bounded_homogeneous_reduction) ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hD0)]

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
