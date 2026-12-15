import Mathlib
import P.AdjointRelationOfLocalCoordinates_M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.GL.AbsoluteValueBasis

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.GL

theorem sum_mul_apply_single {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] ℚ) (y : Fin n → ℚ) :
    ∑ j, y j * L (Pi.single j 1) = L y := by
  have hy : y = ∑ j, y j • (Pi.single j (1 : ℚ) : Fin n → ℚ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp [map_sum, map_smul]

theorem weighted_sum_cancellation {n s' ℓ : ℕ} (μ : Fin n → ℚ) (κ : Fin n → Fin s' → ℚ) (κ' : Fin n → Fin ℓ → ℚ)
    (a : Fin s') (h1 : ∀ i, ∑ j, μ j * κ j i = if a = i then 1 else 0)
    (h2 : ∀ i, ∑ j, μ j * κ' j i = 0) (v : Fin s' → ℂ) (w : Fin ℓ → ℂ) :
    ∑ j, ((μ j : ℚ) : ℂ) * (∑ i, ((κ j i : ℚ) : ℂ) * v i + ∑ i, ((κ' j i : ℚ) : ℂ) * w i) = v a := by
  have e1 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ j i : ℚ) : ℂ) * v i) = (if a = i then 1 else 0) * v i := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * v i) (h1 i)
    simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one,
      Rat.cast_zero] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i) = 0 := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * w i) (h2 i)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, zero_mul] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i))]
  simp_rw [e1, e2]
  simp

theorem continuous_linear_approximation_holds : AnalyticFieldExtensions_1.GL.continuous_linear_approximation := by
  intro n Λ
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Λ
  let h_loc_956 := Module.finBasis ℚ Λ
  let auxiliary_coefficient_bound := Module.finBasis ℚ W
  let P := Λ.projectionOnto W hW
  let Q := W.projectionOnto Λ hW.symm
  let ProjectiveBoxChart : Fin (Module.finrank ℚ Λ) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ h_loc_956.repr.toLinearMap ∘ₗ P
  let h_loc_1363 : Fin (Module.finrank ℚ W) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ auxiliary_coefficient_bound.repr.toLinearMap ∘ₗ Q
  have hLμ : ∀ a i, ProjectiveBoxChart i (h_loc_956 a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [ProjectiveBoxChart, P, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have h_loc_1198 : ∀ a i, ProjectiveBoxChart i (auxiliary_coefficient_bound a : Fin n → ℚ) = 0 := by
    intro a i
    simp [ProjectiveBoxChart, P, Submodule.projectionOnto_apply_right]
  have h_loc_12119 : ∀ a i, h_loc_1363 i (h_loc_956 a : Fin n → ℚ) = 0 := by
    intro a i
    simp [h_loc_1363, Q, Submodule.projectionOnto_apply_right]
  have h_loc_23809 : ∀ a i, h_loc_1363 i (auxiliary_coefficient_bound a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [h_loc_1363, Q, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have h_mem_1852 : ∀ i, ∀ v ∈ Λ, h_loc_1363 i v = 0 := by
    intro i v wed_100
    have : Q v = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hW.symm).mpr wed_100
    simp [h_loc_1363, this]
  have h_mem_1416 : ∀ x : Fin n → ℚ, x = ∑ i, ProjectiveBoxChart i x • (h_loc_956 i : Fin n → ℚ) + ∑ i, h_loc_1363 i x • (auxiliary_coefficient_bound i : Fin n → ℚ) := by
    intro x
    have h1 := Submodule.projection_add_projection_eq_self hW x
    have hp : (P x : Fin n → ℚ) = ∑ i, ProjectiveBoxChart i x • (h_loc_956 i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (h_loc_956.sum_repr (P x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    have hq : (Q x : Fin n → ℚ) = ∑ i, h_loc_1363 i x • (auxiliary_coefficient_bound i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (auxiliary_coefficient_bound.sum_repr (Q x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    rw [← hp, ← hq]
    rw [Submodule.projection_apply, Submodule.projection_apply] at h1
    exact h1.symm
  refine ⟨Module.finrank ℚ Λ, Module.finrank ℚ W, fun i => (h_loc_956 i : Fin n → ℚ),
    fun i => (auxiliary_coefficient_bound i : Fin n → ℚ), fun j i => ProjectiveBoxChart i (Pi.single j 1), fun j i => h_loc_1363 i (Pi.single j 1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Submodule.finrank_add_eq_of_isCompl hW
    simpa using this
  · exact h_loc_956.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (h_loc_956 i).2
    · intro v wed_100
      have := h_loc_956.sum_repr ⟨v, wed_100⟩
      have h2 : v = ∑ i, h_loc_956.repr ⟨v, wed_100⟩ i • (h_loc_956 i : Fin n → ℚ) := by
        have h3 := congrArg Subtype.val this
        rw [Submodule.coe_sum] at h3
        simp only [Submodule.coe_smul] at h3
        exact h3.symm
      rw [h2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro j
    exact h_mem_1416 _
  · intro j
    constructor
    · intro h
      funext i
      exact h_mem_1852 i _ h
    · intro h
      rw [h_mem_1416 (Pi.single j 1)]
      have h0 : ∀ i, h_loc_1363 i (Pi.single j 1) = 0 := fun i => congrFun h i
      simp only [h0, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_loc_956 i).2
  · intro x hx
    funext a
    have := h_mem_1852 a _ hx
    rw [map_sum] at this
    simpa [map_smul, h_loc_23809] using this
  · intro u h_loc_4744 h_arg_3760 heq
    have hz := fun j => congrFun heq j
    simp only at hz
    have exists_root_action_scalar : ∀ a (h_loc_4744 : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((h_loc_956 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((ProjectiveBoxChart i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_loc_4744.1 i) +
          ∑ i, ((h_loc_1363 i (Pi.single j 1) : ℚ) : ℂ) * h_loc_4744.2 i) = u a + h_loc_4744.1 a := by
      intro a h_loc_4744
      refine weighted_sum_cancellation _ _ _ a (fun i => ?_) (fun i => ?_) (fun i => u i + h_loc_4744.1 i) h_loc_4744.2
      · rw [sum_mul_apply_single, hLμ]
      · rw [sum_mul_apply_single, h_loc_12119]
    have grading_compatibility_of_conjugation : ∀ a (h_loc_4744 : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((auxiliary_coefficient_bound a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((ProjectiveBoxChart i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_loc_4744.1 i) +
          ∑ i, ((h_loc_1363 i (Pi.single j 1) : ℚ) : ℂ) * h_loc_4744.2 i) = h_loc_4744.2 a := by
      intro a h_loc_4744
      simp_rw [add_comm (∑ i, ((ProjectiveBoxChart i (Pi.single _ 1) : ℚ) : ℂ) * (u i + h_loc_4744.1 i))]
      refine weighted_sum_cancellation _ _ _ a (fun i => ?_) (fun i => ?_) h_loc_4744.2 (fun i => u i + h_loc_4744.1 i)
      · rw [sum_mul_apply_single, h_loc_23809]
      · rw [sum_mul_apply_single, h_loc_1198]
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · have := exists_root_action_scalar a h_loc_4744
      rw [show (∑ j, (((h_loc_956 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((ProjectiveBoxChart i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_loc_4744.1 i) +
          ∑ i, ((h_loc_1363 i (Pi.single j 1) : ℚ) : ℂ) * h_loc_4744.2 i)) =
          ∑ j, (((h_loc_956 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((ProjectiveBoxChart i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_arg_3760.1 i) +
          ∑ i, ((h_loc_1363 i (Pi.single j 1) : ℚ) : ℂ) * h_arg_3760.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], exists_root_action_scalar a h_arg_3760] at this
      exact (add_left_cancel this).symm
    · have := grading_compatibility_of_conjugation a h_loc_4744
      rw [show (∑ j, (((auxiliary_coefficient_bound a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((ProjectiveBoxChart i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_loc_4744.1 i) +
          ∑ i, ((h_loc_1363 i (Pi.single j 1) : ℚ) : ℂ) * h_loc_4744.2 i)) =
          ∑ j, (((auxiliary_coefficient_bound a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((ProjectiveBoxChart i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_arg_3760.1 i) +
          ∑ i, ((h_loc_1363 i (Pi.single j 1) : ℚ) : ℂ) * h_arg_3760.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], grading_compatibility_of_conjugation a h_arg_3760] at this
      exact this.symm


theorem exists_linear_indep_on_spanning {n ℓ : ℕ} (v : Fin n → Fin ℓ → ℚ) :
    ∃ I : Finset (Fin n), LinearIndepOn ℚ v (I : Set (Fin n)) ∧
      ∀ i, v i ∈ Submodule.span ℚ (v '' (I : Set (Fin n))) := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Finset (Fin n) => LinearIndepOn ℚ v (I : Set (Fin n)))
    Finset.card ⟨∅, by simp [linearIndepOn_empty]⟩
  rw [Finset.mem_filter] at hI
  refine ⟨I, hI.2, fun i => ?_⟩
  by_cases hi : i ∈ I
  · exact Submodule.subset_span (Set.mem_image_of_mem v (Finset.mem_coe.mpr hi))
  · by_contra commuting_matrix_polynomial_relation
    have h_mem_1598 : LinearIndepOn ℚ v ((insert i I : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hi)]
      exact ⟨hI.2, commuting_matrix_polynomial_relation⟩
    have := hmax (insert i I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_mem_1598⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem abs_adjugate_entry_le_1 {ℓ : ℕ} (SeparatingRingProjections : Matrix (Fin ℓ) (Fin ℓ) ℤ) (X : ℤ) (hX1 : 1 ≤ X)
    (hX : ∀ k l, |SeparatingRingProjections k l| ≤ X) (i j : Fin ℓ) : |SeparatingRingProjections.adjugate i j| ≤ ℓ.factorial * X ^ ℓ := by
  rw [Matrix.adjugate_apply]
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := SeparatingRingProjections.updateRow j (Pi.single i 1)) (x := X) ?_
  · simpa [nsmul_eq_mul] using h
  · intro k l
    simp only [AbsoluteValue.abs_apply]
    by_cases hk : k = j
    · subst hk
      rw [Matrix.updateRow_self]
      by_cases hl : l = i
      · subst hl
        simp
        omega
      · simp [hl]
        omega
    · rw [Matrix.updateRow_ne hk]
      exact hX k l

theorem norm_mul_vec_le_of_entry_bound {ℓ : ℕ} (InvolutionPreservingRepresentation : Matrix (Fin ℓ) (Fin ℓ) ℂ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i j, ‖InvolutionPreservingRepresentation i j‖ ≤ K) (y : Fin ℓ → ℂ) : ‖Matrix.mulVec InvolutionPreservingRepresentation y‖ ≤ ℓ * K * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, InvolutionPreservingRepresentation i j * y j‖ ≤ ∑ j, ‖InvolutionPreservingRepresentation i j * y j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin ℓ, K * ‖y‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hK i j) (norm_le_pi_norm y j) (norm_nonneg _) hK0
    _ = ℓ * K * ‖y‖ := by simp; ring

theorem norm_le_mul_norm_mul_vec {ℓ : ℕ} (SeparatingRingProjections : Matrix (Fin ℓ) (Fin ℓ) ℤ) (dif_105 : SeparatingRingProjections.det ≠ 0) (X : ℤ)
    (hX1 : 1 ≤ X) (hX : ∀ k l, |SeparatingRingProjections k l| ≤ X) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * ‖Matrix.mulVec (SeparatingRingProjections.map (Int.cast : ℤ → ℂ)) E‖ := by
  have hadj : (SeparatingRingProjections.map (Int.cast : ℤ → ℂ)).adjugate = SeparatingRingProjections.adjugate.map (Int.cast : ℤ → ℂ) :=
    ((Int.castRingHom ℂ).map_adjugate SeparatingRingProjections).symm
  have h_loc_14991 : (SeparatingRingProjections.map (Int.cast : ℤ → ℂ)).det = (SeparatingRingProjections.det : ℂ) :=
    ((Int.castRingHom ℂ).map_det SeparatingRingProjections).symm
  have key : (SeparatingRingProjections.map (Int.cast : ℤ → ℂ)).det • E =
      Matrix.mulVec (SeparatingRingProjections.map (Int.cast : ℤ → ℂ)).adjugate (Matrix.mulVec (SeparatingRingProjections.map (Int.cast : ℤ → ℂ)) E) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : ‖E‖ ≤ ‖(SeparatingRingProjections.map (Int.cast : ℤ → ℂ)).det • E‖ := by
    rw [norm_smul, h_loc_14991]
    have : (1 : ℝ) ≤ ‖(SeparatingRingProjections.det : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs dif_105
    nlinarith [norm_nonneg E]
  rw [key] at h1
  refine h1.trans (norm_mul_vec_le_of_entry_bound _ _ (by positivity) (fun i j => ?_) _)
  rw [hadj, Matrix.map_apply, Complex.norm_intCast]
  have := abs_adjugate_entry_le_1 SeparatingRingProjections X hX1 hX i j
  have h2 : ((|SeparatingRingProjections.adjugate i j| : ℤ) : ℝ) ≤ ((ℓ.factorial * X ^ ℓ : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at h2
  exact h2

theorem rational_matrix_denominator_bound (ℓ d0 : ℕ) (has_matrix_derivative_at_ratio : 1 ≤ d0) (A : Matrix (Fin ℓ) (Fin ℓ) ℚ)
    (hA : LinearIndependent ℚ (fun k => A k)) (z : Fin ℓ → Fin ℓ → ℤ)
    (hz : ∀ k l, (d0 : ℚ) * A k l = z k l) (has_normalized_inverse_data : ℝ) (h_le_2249 : 1 ≤ has_normalized_inverse_data)
    (hb : ∀ k l, |((A k l : ℚ) : ℝ)| ≤ has_normalized_inverse_data) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ ℓ * ℓ.factorial * (2 * d0 * has_normalized_inverse_data) ^ ℓ * d0 *
      ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
  let SeparatingRingProjections : Matrix (Fin ℓ) (Fin ℓ) ℤ := Matrix.of z
  have is_unit_of_matrix_base_change : SeparatingRingProjections.map (Int.cast : ℤ → ℚ) = (d0 : ℚ) • A := by
    ext k l
    simp [SeparatingRingProjections, ← hz k l]
  have h_loc_3858 : A.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hA)).ne_zero
  have dif_105 : SeparatingRingProjections.det ≠ 0 := by
    intro h0
    have h1 : ((SeparatingRingProjections.det : ℤ) : ℚ) = (SeparatingRingProjections.map (Int.cast : ℤ → ℚ)).det :=
      (Int.castRingHom ℚ).map_det SeparatingRingProjections
    rw [is_unit_of_matrix_base_change, Matrix.det_smul, h0, Int.cast_zero] at h1
    have hd : (d0 : ℚ) ≠ 0 := by exact_mod_cast (by omega : d0 ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ hd) h_loc_3858 h1.symm
  have h_loc_17356 : (1 : ℝ) ≤ d0 := by exact_mod_cast has_matrix_derivative_at_ratio
  set X : ℤ := max ⌈(d0 : ℝ) * has_normalized_inverse_data⌉ 1 with h_loc_21112
  have hX1 : 1 ≤ X := le_max_right _ _
  have hzr : ∀ k l, ((z k l : ℤ) : ℝ) = (d0 : ℝ) * ((A k l : ℚ) : ℝ) := by
    intro k l
    have := congrArg (fun q : ℚ => (q : ℝ)) (hz k l)
    push_cast at this
    exact this.symm
  have hX : ∀ k l, |SeparatingRingProjections k l| ≤ X := by
    intro k l
    have h1 : ((|z k l| : ℤ) : ℝ) ≤ (d0 : ℝ) * has_normalized_inverse_data := by
      push_cast
      rw [hzr, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d0)]
      exact mul_le_mul_of_nonneg_left (hb k l) (by positivity)
    have h2 : |z k l| ≤ ⌈(d0 : ℝ) * has_normalized_inverse_data⌉ := by
      have := h1.trans (Int.le_ceil ((d0 : ℝ) * has_normalized_inverse_data))
      exact_mod_cast this
    exact h2.trans (le_max_left _ _)
  have h_loc_24704 : (X : ℝ) ≤ 2 * d0 * has_normalized_inverse_data := by
    have h1 : ((X : ℤ) : ℝ) = max ((⌈(d0 : ℝ) * has_normalized_inverse_data⌉ : ℤ) : ℝ) 1 := by
      rw [h_loc_21112]; push_cast; rfl
    rw [h1]
    have h2 := Int.ceil_lt_add_one ((d0 : ℝ) * has_normalized_inverse_data)
    have h3 : (1 : ℝ) ≤ d0 * has_normalized_inverse_data := by nlinarith
    apply max_le <;> nlinarith
  have h_cont_63 : Matrix.mulVec (SeparatingRingProjections.map (Int.cast : ℤ → ℂ)) E = (d0 : ℂ) • fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrArg (fun q : ℚ => (q : ℂ)) (hz k l)
    push_cast at this
    simp only [SeparatingRingProjections, Matrix.of_apply]
    rw [← this]
    ring
  have h := norm_le_mul_norm_mul_vec SeparatingRingProjections dif_105 X hX1 hX E
  rw [h_cont_63, norm_smul, Complex.norm_natCast] at h
  refine h.trans ?_
  have h_loc_24386 : (0 : ℝ) ≤ X := by exact_mod_cast (zero_le_one.trans hX1)
  have hp : (X : ℝ) ^ ℓ ≤ (2 * d0 * has_normalized_inverse_data) ^ ℓ := pow_le_pow_left₀ h_loc_24386 h_loc_24704 ℓ
  have hn := norm_nonneg (fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l)
  have : (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) ≤ ℓ * ℓ.factorial * (2 * d0 * has_normalized_inverse_data) ^ ℓ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  calc (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) * ((d0 : ℝ) * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖)
      = ((ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by ring
    _ ≤ ℓ * ℓ.factorial * (2 * d0 * has_normalized_inverse_data) ^ ℓ * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
        gcongr

theorem general_linear_finite_property : AnalyticFieldExtensions_1.GL.rational_row_selection_norm_bound := by
  intro n ℓ T hT ε d0 has_matrix_derivative_at_ratio hint C hC
  classical
  choose valuation_subring_coordinate_criterion hzf using hint
  have exi_115 : ∀ᶠ m in IrreducibleChartCriterion, ∃ I : Finset (Fin n), LinearIndepOn ℚ (ε m) (I : Set (Fin n)) ∧
      ∀ i, ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) :=
    Eventually.of_forall fun m => exists_linear_indep_on_spanning (ε m)
  obtain ⟨I, hI⟩ := (Ultrafilter.eventually_exists_iff (f := Filter.hyperfilter ℕ)).mp exi_115
  let sublattice_degree_inequalities : Fin I.card → Fin n := fun k => (I.equivFin.symm k : Fin n)
  have hrange : Set.range sublattice_degree_inequalities = (I : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (I.equivFin.symm k).2
    · intro hx
      exact ⟨I.equivFin ⟨x, hx⟩, by simp [sublattice_degree_inequalities]⟩
  have hli : ∀ m, LinearIndepOn ℚ (ε m) (I : Set (Fin n)) →
      LinearIndependent ℚ (fun k => ε m (sublattice_degree_inequalities k)) := by
    intro m h
    exact h.linearIndependent.comp (fun k => I.equivFin.symm k) I.equivFin.symm.injective
  have hlo_136 : ∀ m, Submodule.span ℚ (ε m '' (I : Set (Fin n))) =
      Submodule.span ℚ (Set.range fun k => ε m (sublattice_degree_inequalities k)) := by
    intro m
    rw [← hrange, ← Set.range_comp]
    rfl
  have hρ : ∀ m i, ∃ c : Fin I.card → ℚ,
      ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) → ε m i = ∑ k, c k • ε m (sublattice_degree_inequalities k) := by
    intro m i
    by_cases h : ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n)))
    · rw [hlo_136, Submodule.mem_span_range_iff_exists_fun] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, fun _ => hc.symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ρ hρ using hρ
  refine ⟨I.card, sublattice_degree_inequalities, ρ, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hI.exists
    have := (hli m hm.1).fintype_card_le_finrank
    simpa using this
  · filter_upwards [hI] with m hm i
    exact hρ m i (hm.2 i)
  · intro hℓ
    subst hℓ
    set Q : ℝ := I.card * I.card.factorial * (2 * d0 * max C 1) ^ I.card * d0 with hQ
    refine ⟨((I.card + 1 : ℕ) : ℝ), ?_⟩
    filter_upwards [hI, hC, hT.1.eventually_ge_atTop Q] with m hm mem_of_coeff_mem h_mem_229 E
    have pol_110 : 1 ≤ T m := hT.2 m
    have h_le_2249 : 1 ≤ max C 1 * T m := by
      have := le_max_right C 1
      nlinarith
    have hb : ∀ k l, |((Matrix.of (fun k l => ε m (sublattice_degree_inequalities k) l) k l : ℚ) : ℝ)| ≤ max C 1 * T m := by
      intro k l
      simp only [Matrix.of_apply]
      refine (mem_of_coeff_mem (sublattice_degree_inequalities k) l).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith)
    have hz : ∀ k l, (d0 : ℚ) * Matrix.of (fun k l => ε m (sublattice_degree_inequalities k) l) k l = valuation_subring_coordinate_criterion m (sublattice_degree_inequalities k) l := by
      intro k l
      simp only [Matrix.of_apply]
      exact hzf m (sublattice_degree_inequalities k) l
    have h := rational_matrix_denominator_bound I.card d0 has_matrix_derivative_at_ratio (Matrix.of fun k l => ε m (sublattice_degree_inequalities k) l) (hli m hm.1)
      (fun k l => valuation_subring_coordinate_criterion m (sublattice_degree_inequalities k) l) hz (max C 1 * T m) h_le_2249 hb E
    simp only [Matrix.of_apply] at h
    refine h.trans ?_
    have hn := norm_nonneg (fun k => ∑ l, ((ε m (sublattice_degree_inequalities k) l : ℚ) : ℂ) * E l)
    rw [Real.rpow_natCast]
    have e1 : (I.card : ℝ) * I.card.factorial * (2 * d0 * (max C 1 * T m)) ^ I.card * d0 =
        Q * T m ^ I.card := by
      rw [hQ, mul_pow]
      ring
    rw [e1]
    have : Q * T m ^ I.card ≤ T m ^ (I.card + 1) := by
      rw [pow_succ]
      have : 0 ≤ T m ^ I.card := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this hn


theorem norm_sub_le_of_same_grid_cell {tez_100 twm_100 c : ℂ} {s : ℝ} (hs : 0 < s)
    (h1 : ⌊(tez_100 - c).re / s⌋ = ⌊(twm_100 - c).re / s⌋) (h2 : ⌊(tez_100 - c).im / s⌋ = ⌊(twm_100 - c).im / s⌋) :
    ‖tez_100 - twm_100‖ ≤ 2 * s := by
  have a1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have a2 := Int.abs_sub_lt_one_of_floor_eq_floor h2
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at a1 a2
  have e1 : (tez_100 - c).re - (twm_100 - c).re = (tez_100 - twm_100).re := by simp
  have e2 : (tez_100 - c).im - (twm_100 - c).im = (tez_100 - twm_100).im := by simp
  rw [e1] at a1
  rw [e2] at a2
  calc ‖tez_100 - twm_100‖ ≤ |(tez_100 - twm_100).re| + |(tez_100 - twm_100).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * s := by linarith

theorem floor_mem_symmetric_interval {y R : ℝ} (h : |y| ≤ R) :
    ⌊y⌋ ∈ Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) := by
  rw [Finset.mem_Icc]
  have h1 := abs_le.mp h
  have f1 := Int.sub_one_lt_floor y
  have f2 := Int.floor_le y
  have c1 := Int.le_ceil R
  constructor
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith

theorem integer_box_card (k : ℕ) (M : ℤ) (hM : 0 ≤ M) :
    (((Fintype.piFinset fun _ : Fin k => Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).card : ℕ) : ℝ) =
      ((2 * (M : ℝ) + 1) ^ 2) ^ k := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_product]
  have h := Int.card_Icc_of_le (a := -M) (b := M) (by omega)
  have h2 : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
    have h' : (((Finset.Icc (-M) M).card : ℤ) : ℝ) = ((M + 1 - -M : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  push_cast
  rw [h2]
  ring

theorem general_linear_finite_bound : AnalyticFieldExtensions_1.GL.simultaneous_small_oscillation_subfamily := by
  intro h_arg_11685 hpc α T hT S k φ hφ hS
  classical
  obtain ⟨η, hη, h_le_6695⟩ := hS
  have val_151 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set η' : ℝ := η / (16 * ((k : ℝ) + 1)) with h_arg_8028
  have complex_coordinates : 0 < η' := by positivity
  have h_loc_13417 : η / 2 = η' * ((8 * (k + 1) : ℕ) : ℝ) := by
    rw [h_arg_8028]
    push_cast
    field_simp
    ring
  have pol_110 : ∀ m, 1 ≤ T m := hT.2
  have adj_101 : ∀ m, 0 ≤ T m := fun m => zero_le_one.trans (pol_110 m)
  have hu1 : ∀ m, 1 ≤ T m ^ η' := fun m => Real.one_le_rpow (pol_110 m) complex_coordinates.le
  have ten_101 : ∀ m (j : ℕ), T m ^ (η' * (j : ℝ)) = (T m ^ η') ^ j := fun m j => by
    rw [Real.rpow_mul (adj_101 m), Real.rpow_natCast]
  choose C hC using fun i => hφ i η' complex_coordinates
  set Cb : ℝ := 1 + ∑ i, |C i| with h_loc_3918
  have h_le_1074 : 1 ≤ Cb := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i))
    linarith
  have h_loc_17455 : ∀ i, C i ≤ Cb := fun i => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (C j))
      (Finset.mem_univ i)
    have := le_abs_self (C i)
    linarith
  let commutant_of_repeated_blocks : Fin k → ℕ → ℂ := fun i m =>
    if h : ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C i * T m ^ η' then h.choose else 0
  have h_loc_24000 : ∀ᶠ m in IrreducibleChartCriterion, ∀ i, ∀ x ∈ S m, ‖φ i m x - commutant_of_repeated_blocks i m‖ ≤ Cb * T m ^ η' := by
    filter_upwards [Filter.eventually_all.mpr hC] with m hm i x hx
    have h := hm i
    simp only [commutant_of_repeated_blocks, dif_pos h]
    exact (h.choose_spec x hx).trans
      (mul_le_mul_of_nonneg_right (h_loc_17455 i) (Real.rpow_nonneg (adj_101 m) _))
  let s : ℕ → ℝ := fun m => (T m ^ η')⁻¹ / 2
  have hs : ∀ m, 0 < s m := fun m => by
    have := hu1 m
    have : 0 < T m ^ η' := by linarith
    simp only [s]
    positivity
  let InvolutionPreservingRepresentation : ℕ → ℤ := fun m => ⌈Cb * T m ^ η' / s m⌉ + 1
  let cell : ℕ → α → Fin k → ℤ × ℤ := fun m x i =>
    (⌊(φ i m x - commutant_of_repeated_blocks i m).re / s m⌋, ⌊(φ i m x - commutant_of_repeated_blocks i m).im / s m⌋)
  let box : ℕ → Finset (Fin k → ℤ × ℤ) := fun m =>
    Fintype.piFinset fun _ => Finset.Icc (-InvolutionPreservingRepresentation m) (InvolutionPreservingRepresentation m) ×ˢ Finset.Icc (-InvolutionPreservingRepresentation m) (InvolutionPreservingRepresentation m)
  let local_orbit_comparison : ℕ → Finset (Finset α) := fun m =>
    (box m).image fun v => (S m).filter fun x => cell m x = v
  have hK : ∀ᶠ m in IrreducibleChartCriterion, ((4 * Cb + 5) ^ 2) ^ k ≤ T m ^ η' :=
    ((tendsto_rpow_atTop complex_coordinates).comp hT.1).eventually_ge_atTop _
  have hcov : ∀ᶠ m in IrreducibleChartCriterion, ((local_orbit_comparison m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ local_orbit_comparison m, x ∈ B := by
    filter_upwards [h_loc_24000, hK] with m hm h_le_6180
    refine ⟨?_, fun x hx => ?_⟩
    · have h1 : ((local_orbit_comparison m).card : ℝ) ≤ ((box m).card : ℝ) := by exact_mod_cast Finset.card_image_le
      have hlo_118 : 0 ≤ Cb * T m ^ η' / s m := by
        have := hu1 m
        have := hs m
        positivity
      have first_period_eq : 0 ≤ InvolutionPreservingRepresentation m := by
        have := Int.ceil_nonneg hlo_118
        simp only [InvolutionPreservingRepresentation]
        omega
      have h2 : ((box m).card : ℝ) = ((2 * (InvolutionPreservingRepresentation m : ℝ) + 1) ^ 2) ^ k := integer_box_card k (InvolutionPreservingRepresentation m) first_period_eq
      have hu := hu1 m
      have hR : Cb * T m ^ η' / s m = 2 * Cb * (T m ^ η') ^ 2 :=   by
        simp only [s]
        have : T m ^ η' ≠ 0 := by positivity
        field_simp
      have hM : 2 * (InvolutionPreservingRepresentation m : ℝ) + 1 ≤ (4 * Cb + 5) * (T m ^ η') ^ 2 := by
        have hc := Int.ceil_lt_add_one (Cb * T m ^ η' / s m)
        have hu2 : 1 ≤ (T m ^ η') ^ 2 := one_le_pow₀ hu
        simp only [InvolutionPreservingRepresentation]
        push_cast
        rw [hR] at hc ⊢
        nlinarith
      have hMp : 0 ≤ 2 * (InvolutionPreservingRepresentation m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ InvolutionPreservingRepresentation m := by exact_mod_cast first_period_eq
        linarith
      have h3 : ((2 * (InvolutionPreservingRepresentation m : ℝ) + 1) ^ 2) ^ k ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
        gcongr
      rw [h_loc_13417, ten_101]
      calc ((local_orbit_comparison m).card : ℝ) ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
            rw [← h2] at h3
            exact h1.trans h3
        _ = ((4 * Cb + 5) ^ 2) ^ k * (T m ^ η') ^ (4 * k) := by
            rw [show ((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2 = (4 *    Cb + 5) ^ 2 * (T m ^ η') ^ 4 by ring,
              mul_pow, ← pow_mul, ← pow_mul (T m ^ η') 4 k]
        _ ≤ T m ^ η' * (T m ^ η') ^ (4 * k) := by
            gcongr
        _ = (T m ^ η') ^ (4 * k + 1) := by ring
        _ ≤ (T m ^ η') ^ (8 * (k + 1)) := pow_le_pow_right₀ hu     (by omega)
    · refine ⟨(S m).filter fun y => cell m y = cell m x,
        Finset.mem_image.mpr ⟨cell m x, ?_, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_product]
      have hb := hm i x hx
      have twisted_real_part_cosine_bound : |(φ i m x - commutant_of_repeated_blocks i m).re / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) (hs m).le
      have has_fderiv_at_im_of_has_deriv_at : |(φ i m x - commutant_of_repeated_blocks i m).im / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans hb) (hs m).le
      exact ⟨floor_mem_symmetric_interval twisted_real_part_cosine_bound, floor_mem_symmetric_interval has_fderiv_at_im_of_has_deriv_at⟩
  obtain ⟨S', hsub, h_loc_15676, hB⟩ := hpc α T hT.1 S η hη h_le_6695 local_orbit_comparison hcov
  have eva_108 : Nonempty α := by
    obtain ⟨m, hm⟩ := h_le_6695.exists
    have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [pol_110 m]) η
    have hc : 0 < (S m).card := by exact_mod_cast this.trans_le hm
    obtain ⟨x, _⟩ := Finset.card_pos.mp hc
    exact ⟨x⟩
  let x0 : ℕ → α := fun m => if h : (S' m).Nonempty then h.choose else Classical.arbitrary α
  have hx0 : ∀ᶠ m in IrreducibleChartCriterion, x0 m ∈ S' m := by
    obtain ⟨h_le_4011, _, hS'⟩ := h_loc_15676
    filter_upwards [hS'] with m hm
    have : 0 < T m ^ h_le_4011 := Real.rpow_pos_of_pos (by linarith [pol_110 m]) h_le_4011
    have hc : 0 < (S' m).card := by exact_mod_cast this.trans_le hm
    have hn := Finset.card_pos.mp hc
    simp only [x0, dif_pos hn]
    exact hn.choose_spec
  refine ⟨S', x0, η', hsub, h_loc_15676, complex_coordinates, hx0, fun i => ?_⟩
  filter_upwards [hB, hx0] with m weight_le h_le_1704 x hx
  obtain ⟨B, h_mem_624, h_subset_80⟩ := weight_le
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h_mem_624
  have c1 := (Finset.mem_filter.mp (h_subset_80 hx)).2
  have c2 := (Finset.mem_filter.mp (h_subset_80 h_le_1704)).2
  have hc : cell m x i = cell m (x0 m) i := by rw [c1, c2]
  simp only [cell, Prod.mk.injEq] at hc
  have := norm_sub_le_of_same_grid_cell (hs m) hc.1 hc.2
  calc ‖φ i m x - φ i m (x0 m)‖ ≤ 2 * s m := this
    _ = T m ^ (-η') := by
        simp only [s]
        rw [Real.rpow_neg (adj_101 m)]
        ring

end

end AnalyticFieldExtensions_1.GL.AbsoluteValueBasis
