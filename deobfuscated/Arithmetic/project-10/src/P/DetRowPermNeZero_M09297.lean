module
public import P.ArithmeticSpecialization_M44687

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial IntermediateField Equiv

section Pivot
open scoped Matrix
variable {K : Type} [Field K] {s : ℕ}

def permuted_coordinate_matrix (r : Fin s → Fin s → K) (π : Perm (Fin s)) (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun b => if b.val < k then r (π b) else Pi.single b 1

theorem det_row_perm_ne_zero {M : Matrix (Fin s) (Fin s) K} (σ : Perm (Fin s)) (h : M.det ≠ 0) :
    (M.submatrix σ id).det ≠ 0 := by
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or (Perm.sign σ) with hσ | hσ <;> simp [hσ, h]

theorem exists_permutation_preserving_later_minors (r : Fin s → Fin s → K) (π : Perm (Fin s)) {k : ℕ} (hk : k < s)
    (h : ∀ k', k + 1 ≤ k' → (permuted_coordinate_matrix r π k').det ≠ 0) :
    ∃ π' : Perm (Fin s), ∀ k', k ≤ k' → (permuted_coordinate_matrix r π' k').det ≠ 0 := by
  classical
  obtain ⟨transfer_of_algebraic_independent_images, h_le_515⟩ : ∃ transfer_of_algebraic_independent_images : Fin s, transfer_of_algebraic_independent_images.val = k := ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) K, M = permuted_coordinate_matrix r π (k + 1) := ⟨_, rfl⟩
  have first_period_eq : M.det ≠ 0 := hM ▸ h (k + 1) le_rfl
  obtain ⟨x, hx⟩ : ∃ x : Fin s → K, x = Pi.single transfer_of_algebraic_independent_images 1 := ⟨_, rfl⟩
  have hsum : ∑ b, (x ᵥ* M⁻¹) b • M b = x := by
    have h1 : (x ᵥ* M⁻¹) ᵥ* M = x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 first_period_eq), Matrix.vecMul_one]
    conv_rhs => rw [← h1]
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  obtain ⟨a, hak, hca⟩ : ∃ a : Fin s, a.val < k + 1 ∧ (x ᵥ* M⁻¹) a ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := congrFun hsum transfer_of_algebraic_independent_images
    rw [Finset.sum_apply] at h1
    have h0 : ∑ b, ((x ᵥ* M⁻¹) b • M b) transfer_of_algebraic_independent_images = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val < k + 1
      · simp [hno b hb]
      · have h_loc_1268 : transfer_of_algebraic_independent_images ≠ b := by rintro rfl; omega
        have hMb : M b transfer_of_algebraic_independent_images = 0 :=     by
          rw [hM, permuted_coordinate_matrix, Matrix.of_apply, ite_eq_right hb, Pi.single_apply, ite_eq_right h_loc_1268]
        rw [Pi.smul_apply, hMb, smul_zero]
    rw [h0, hx, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have dif_105 : (M.updateRow a x).det = (x ᵥ* M⁻¹) a * M.det := by
    conv_lhs => rw [← hsum]
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  have hswap : ∀ k', k + 1 ≤ k' →
      permuted_coordinate_matrix r (π * swap a transfer_of_algebraic_independent_images) k' = (permuted_coordinate_matrix r π k').submatrix (swap a transfer_of_algebraic_independent_images) id := by
    intro k' hk'
    ext b j
    simp only [permuted_coordinate_matrix, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id]
    by_cases hb : b.val < k'
    · have qua_113 : (swap a transfer_of_algebraic_independent_images b).val < k' := by
        rcases eq_or_ne b a with h1 | h1
        · rw [h1, swap_apply_left]; omega
        rcases eq_or_ne b transfer_of_algebraic_independent_images with h2 | h2
        · rw [h2, swap_apply_right]; omega
        · rw [swap_apply_of_ne_of_ne h1 h2]; exact hb
      simp [hb, qua_113]
    · have h1 : b ≠ a := by rintro rfl; omega
      have h2 : b ≠ transfer_of_algebraic_independent_images := by rintro rfl; omega
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hsub : permuted_coordinate_matrix r (π * swap a transfer_of_algebraic_independent_images) k = (M.updateRow a x).submatrix (swap a transfer_of_algebraic_independent_images) id := by
    ext b j
    simp only [permuted_coordinate_matrix, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id, Matrix.updateRow_apply]
    rcases eq_or_ne b transfer_of_algebraic_independent_images with rfl | h_loc_1268
    · simp [h_le_515, hx]
    rcases eq_or_ne b a with rfl | hba
    · have hbv : b.val < k := by
        have : b.val ≠ k := fun e => h_loc_1268 (Fin.ext (e.trans h_le_515.symm))
        omega
      simp [hbv, hM, permuted_coordinate_matrix, Ne.symm h_loc_1268, h_le_515]
    · have hbv : b.val ≠ k := fun e => h_loc_1268 (Fin.ext (e.trans h_le_515.symm))
      rw [swap_apply_of_ne_of_ne hba h_loc_1268]
      simp only [hba, ite_false, hM, permuted_coordinate_matrix, Matrix.of_apply]
      by_cases hb : b.val < k
      · simp [hb, show b.val < k + 1 by omega]
      · simp [hb, show ¬ b.val < k + 1 by omega]
  refine ⟨π * swap a transfer_of_algebraic_independent_images, fun k' hk' => ?_⟩
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · rw [hsub]
    exact det_row_perm_ne_zero _ (by rw [dif_105]; exact mul_ne_zero hca first_period_eq)
  · rw [hswap k' hlt]
    exact det_row_perm_ne_zero _ (h k' hlt)

theorem exists_permutation_all_minors_ne_zero (r : Fin s → Fin s → K) (hr : (Matrix.of r).det ≠ 0) :
    ∃ π : Perm (Fin s), ∀ k, (permuted_coordinate_matrix r π k).det ≠ 0 := by
  have key : ∀ m ≤ s, ∃ π : Perm (Fin s), ∀ k', s - m ≤ k' → (permuted_coordinate_matrix r π k').det ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, fun k' hk' => ?_⟩
      have hr' : permuted_coordinate_matrix r 1 k' = Matrix.of r := by
        ext b j
        have := b.isLt
        simp [permuted_coordinate_matrix, show b.val < k' by omega]
      rw [hr']
      exact hr
    | succ m ih =>
      intro hm
      obtain ⟨π, hπ⟩ := ih (by omega)
      exact exists_permutation_preserving_later_minors r π (k := s - (m + 1)) (by omega) fun k' hk' => hπ k' (by omega)
  obtain ⟨π, hπ⟩ := key s le_rfl
  exact ⟨π, fun k => hπ k (by omega)⟩

end Pivot

section Frames
variable {s : ℕ} {Adj_101 : Type}

def truncate_orbit_approximations (k : ℕ) (β : Fin s → Option Adj_101) : Fin s → Option Adj_101 := fun i => if i.val < k then β i else none

def orbit_approximation_size (β : Fin s → Option Adj_101) : ℕ :=
  (Finset.univ.filter fun i => (β i).isSome).sup fun i => i.val + 1

def selected_orbit_index (hs : 0 < s) (β : Fin s → Option Adj_101) : Fin s :=
  ⟨orbit_approximation_size β - 1, by
    have : orbit_approximation_size β ≤ s := Finset.sup_le fun i _ => i.isLt
    omega⟩

theorem eq_none_of_support_bound_le {β : Fin s → Option Adj_101} {i : Fin s} (h : orbit_approximation_size β ≤ i.val) : β i = none := by
  by_contra eva_108
  have : i.val + 1 ≤ orbit_approximation_size β :=
    Finset.le_sup (f := fun i : Fin s => i.val + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 eva_108⟩)
  omega

theorem last_supported_entry_ne_none (hs : 0 < s) {β : Fin s → Option Adj_101} (h : ∃ i, β i ≠ none) :
    β (selected_orbit_index hs β) ≠ none := by
  obtain ⟨i, hi⟩ := h
  have eva_108 : (Finset.univ.filter fun i => (β i).isSome).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hi⟩⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ eva_108 fun i : Fin s => i.val + 1
  have hlj : selected_orbit_index hs β = j := Fin.ext (by simp [selected_orbit_index, orbit_approximation_size, hjs])
  rw [hlj]
  exact Option.isSome_iff_ne_none.1 (Finset.mem_filter.1 hj).2

theorem truncate_update_last_none (hs : 0 < s) (β : Fin s → Option Adj_101) (k : ℕ) :
    truncate_orbit_approximations k (Function.update β (selected_orbit_index hs β) none) = truncate_orbit_approximations (min k (selected_orbit_index hs β).val) β := by
  funext i
  simp only [truncate_orbit_approximations]
  by_cases hi : i = selected_orbit_index hs β
  · subst hi
    simp
  rw [Function.update_of_ne hi]
  have wed_100 : i.val ≠ (selected_orbit_index hs β).val := fun e => hi (Fin.ext e)
  have hp : (selected_orbit_index hs β).val = orbit_approximation_size β - 1 := rfl
  by_cases hlt : i.val < (selected_orbit_index hs β).val
  · by_cases hk : i.val < k
    · simp [hk, show i.val < min k (selected_orbit_index hs β).val by omega]
    · simp [hk, show ¬ i.val < min k (selected_orbit_index hs β).val by omega]
  · have hnone : β i = none := eq_none_of_support_bound_le (by omega)
    simp [hnone, show ¬ i.val < min k (selected_orbit_index hs β).val by omega]

theorem truncate_eq_self_of_length_le {k : ℕ} (hk : s ≤ k) (β : Fin s → Option Adj_101) : truncate_orbit_approximations k β = β := by
  funext i
  simp [truncate_orbit_approximations, show i.val < k by have := i.isLt; omega]

variable {K : extension_index s}

theorem optional_coordinate_update_none (v : Adj_101 → K) (β : Fin s → Option Adj_101) (p : Fin s) :
    optional_coordinate v (Function.update β p none) = Function.update (optional_coordinate v β) p (extension_index_element K p) := by
  funext i
  by_cases hi : i = p
  · subst hi
    simp [optional_coordinate]
  · simp [optional_coordinate, Function.update_of_ne hi]

theorem det_optional_none_eq_one (𝒟 : CoordinateDerivations K) (v : Adj_101 → K) : 𝒟.det (optional_coordinate v fun _ => none) = 1 := by
  have h : (Matrix.of fun a i => 𝒟.D i (optional_coordinate v (fun _ : Fin s => (none : Option Adj_101)) a)) = 1 := by
    ext a i
    simp [optional_coordinate, 𝒟.coord, Matrix.one_apply, eq_comm]
  unfold CoordinateDerivations.det
  rw [h, Matrix.det_one]

theorem distinguished_element_fraction_image {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) (i : Fin s) : IsFractionFieldImage X b (extension_index_element K i) := by
  have h_loc_24704 : ∀ r : ℝ, 1 ≤ r → (1 : ℝ) ≤ X * r := fun r hr => by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hcoe : ((restrict_derivation_to_int (MvPolynomial.X i) : integral_coordinate_family_1 s) : integral_index_type s) =
      algebraMap (extension_index_2 s) (integral_index_type s) (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨restrict_derivation_to_int (MvPolynomial.X i), 1, ?_, ?_, ?_, ?_, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · simp
  · intro χ r hr hχ
    calc ‖χ (restrict_derivation_to_int (MvPolynomial.X i))‖ ≤ r := hχ i
      _ ≤ X * r := by
        have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
        nlinarith [mul_nonneg (sub_nonneg.2 hX2) (sub_nonneg.2 hr)]
      _ ≤ (X * r) ^ b := le_self_pow₀ (h_loc_24704 r hr) (by omega)
  · intro χ r hr _
    rw [map_one, norm_one]
    exact one_le_pow₀ (h_loc_24704 r hr)
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

end Frames

theorem derivation_matrix_of_polynomial_relation (hC : intermediate_integrality_condition) {F : Type} [Field F] {s : ℕ} (D : Fin s → Derivation ℤ F F)
    (u : Fin s → F) (t : F) (p : Fin s) (P : MvPolynomial (Option (Fin s)) ℤ)
    (hP : aeval (fun o => o.elim t u) P = 0) :
    (Matrix.of fun a i => D i (Function.update u p t a)).det * aeval (fun o => o.elim t u) (pderiv none P) =
      -(aeval (fun o => o.elim t u) (pderiv (some p) P) * (Matrix.of fun a i => D i (u a)).det) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) F, M = Matrix.of fun a i => D i (u a) := ⟨_, rfl⟩
  have height_bihomogeneous_le : aeval (fun o => o.elim t u) (pderiv none P) • (fun i => D i t) =
      ∑ a, (-aeval (fun o => o.elim t u) (pderiv (some a) P)) • M a := by
    funext i
    have h := hC F (Option (Fin s)) (D i) (fun o => o.elim t u) P
    rw [hP, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination -h
  have h_loc_12675 : (Matrix.of fun a i => D i (Function.update u p t a)) = M.updateRow p (fun i => D i t) := by
    ext a i
    by_cases ha : a = p
    · subst ha
      simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, ha, hM]
  have hsum := Matrix.det_updateRow_sum M p fun a => -aeval (fun o => o.elim t u) (pderiv (some a) P)
  rw [h_loc_12675, ← hM, mul_comm (Matrix.det _), ← Matrix.det_updateRow_smul, height_bihomogeneous_le, hsum, smul_eq_mul]
  ring

theorem filtered_unit_family_of_integrality (G : ℕ → ℕ) (hC : intermediate_integrality_condition) (hE : fraction_field_image_integral_growth_condition G) : FilteredUnitFamily G := by
  classical
  intro X b s Adj_101 _ _ Θ 𝒟 v hX hs qua_113 hΘ exists_weighted_homogeneous_monic_relation wed_100
  have hb1 : 1 ≤ b := by omega
  set S : Finset (Fin s → Option Adj_101) :=
    Finset.univ.filter fun β => ∀ k, 𝒟.det (optional_coordinate v (truncate_orbit_approximations k β)) ≠ 0 with hS
  have hmem : ∀ β, β ∈ S ↔ ∀ k, 𝒟.det (optional_coordinate v (truncate_orbit_approximations k β)) ≠ 0 := fun β => by simp [hS]
  have h_mem_2324 : (fun _ => none) ∈ S := (hmem _).2 fun k => by
    have h0 : truncate_orbit_approximations k (fun _ : Fin s => (none : Option Adj_101)) = fun _ => none := by
      funext i
      simp [truncate_orbit_approximations]
    rw [h0, det_optional_none_eq_one]
    exact one_ne_zero
  have h_mem_2541 : ∀ β ∈ S, Function.update β (selected_orbit_index hs β) none ∈ S := fun β hβ => (hmem _).2 fun k => by
    rw [truncate_update_last_none]
    exact (hmem β).1 hβ _
  have h_ne_zero_335 : ∀ β ∈ S, 𝒟.det (optional_coordinate v β) ≠ 0 := fun β hβ => by
    have h := (hmem β).1 hβ s
    rwa [truncate_eq_self_of_length_le le_rfl] at h
  let root : S := ⟨fun _ => none, h_mem_2324⟩
  let pos : S → Fin s := fun β => selected_orbit_index hs β.1
  let par : S → S := fun β => ⟨Function.update β.1 (selected_orbit_index hs β.1) none, h_mem_2541 β.1 β.2⟩
  have h_loc_19293 : ∀ (β : S) (o : Option (Fin s)), IsFractionFieldImage X b (o.elim (extension_index_element _ (pos β)) (optional_coordinate v β.1)) := by
    intro β o
    rcases o with _ | i
    · exact distinguished_element_fraction_image hX hb1 _
    · show IsFractionFieldImage X b (optional_coordinate v β.1 i)
      unfold optional_coordinate
      rcases β.1 i with _ | σ
      · exact distinguished_element_fraction_image hX hb1 _
      · exact wed_100 σ
  have hrel : ∀ β : S, ∃ P : MvPolynomial (Option (Fin s)) ℤ, projective_point_field_condition X (G b) P ∧ (β ≠ root →
      aeval (fun o => o.elim (extension_index_element _ (pos β)) (optional_coordinate v β.1)) P = 0 ∧
      aeval (fun o => o.elim (extension_index_element _ (pos β)) (optional_coordinate v β.1)) (pderiv none P) ≠ 0 ∧
      aeval (fun o => o.elim (extension_index_element _ (pos β)) (optional_coordinate v β.1)) (pderiv (some (pos β)) P) ≠ 0) := by
    intro β
    by_cases hβ : β = root
    · exact ⟨0, by simp [projective_point_field_condition, coefficient_height], fun h => absurd hβ h⟩
    · have height_linear_forms_le : 𝒟.det (Function.update (optional_coordinate v β.1) (pos β) (extension_index_element _ (pos β))) ≠ 0 := by
        rw [← optional_coordinate_update_none]
        exact h_ne_zero_335 _ (par β).2
      obtain ⟨P, hPs, hP0, h_mem_1963, hPp⟩ := hE X b s Θ 𝒟 (fun o => o.elim (extension_index_element _ (pos β)) (optional_coordinate v β.1))
        (pos β) hX qua_113 hΘ exists_weighted_homogeneous_monic_relation (h_loc_19293 β) (h_ne_zero_335 _ β.2) height_linear_forms_le
      exact ⟨P, hPs, fun _ => ⟨hP0, h_mem_1963, hPp⟩⟩
  choose P hPs h_loc_15554 using hrel
  refine ⟨S, root, par, pos, P, rfl, fun β => ⟨h_ne_zero_335 _ β.2, hPs β⟩, fun β hβ => ?_, fun H hH => ?_⟩
  · obtain ⟨hP0, h_mem_1963, hPp⟩ := h_loc_15554 β hβ
    have eva_108 : ∃ i, β.1 i ≠ none := by
      by_contra szp_100
      push Not at szp_100
      exact hβ (Subtype.ext (funext szp_100))
    refine ⟨last_supported_entry_ne_none hs eva_108, rfl, hP0, h_mem_1963, hPp, ?_⟩
    have h := derivation_matrix_of_polynomial_relation hC 𝒟.D (optional_coordinate v β.1) (extension_index_element _ (pos β)) (pos β) (P β) hP0
    rw [← optional_coordinate_update_none] at h
    exact h
  · obtain ⟨π, hπ⟩ := exists_permutation_all_minors_ne_zero (fun a i => 𝒟.D i (v (H a))) hH
    refine ⟨π, (hmem _).2 fun k => ?_⟩
    have hm : (Matrix.of fun a i => 𝒟.D i (optional_coordinate v (truncate_orbit_approximations k fun a => some (H (π a))) a)) =
        permuted_coordinate_matrix (fun a i => 𝒟.D i (v (H a))) π k := by
      ext a i
      by_cases ha : a.val < k
      · simp [permuted_coordinate_matrix, truncate_orbit_approximations, optional_coordinate, ha]
      · simp [permuted_coordinate_matrix, truncate_orbit_approximations, optional_coordinate, ha, 𝒟.coord, Pi.single_apply]
    unfold CoordinateDerivations.det
    rw [hm]
    exact hπ k

theorem number_field_intermediate_criterion : filtered_unit_family_of_integral_growth := by
  rintro hC ⟨G₀, hG₀⟩
  exact ⟨G₀, fun G hG hle => filtered_unit_family_of_integrality G hC (hG₀ G hG hle)⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
