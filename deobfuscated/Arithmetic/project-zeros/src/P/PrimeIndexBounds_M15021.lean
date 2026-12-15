module

public import P.ModelPairSubobject_M62985

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

namespace PolynomialMatrixConditions_1

section h_arg_6051

variable {A : Type} [CommRing A]

theorem monomial_coefficient_matrix_mul (a c i j e : ℕ) (h : c + j ≤ i) :
    rectangular_polynomial_matrix (Polynomial.X ^ a : A[X]) i e * rectangular_polynomial_matrix (Polynomial.X ^ c) j i = rectangular_polynomial_matrix (Polynomial.X ^ (a + c)) j e := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [rectangular_polynomial_matrix, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨c + n, by have := n.isLt; omega⟩]
  · simp [add_assoc]
  · intro m _ hm
    have hm' : (m : ℕ) ≠ c + n := fun h' => hm (Fin.ext h')
    simp [hm']
  · simp

theorem trunc_mul_monomial_eq_zero (b c i j : ℕ) (h : b ≤ c) :
    trunc A b i * rectangular_polynomial_matrix (Polynomial.X ^ c : A[X]) j i = 0 := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [trunc, rectangular_polynomial_matrix, ← pow_add, Polynomial.coeff_X_pow, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hr := r.isLt
  by_cases h1 : (r : ℕ) = m
  · have h2 : ¬ ((m : ℕ) = c + n) := by omega
    simp [h2]
  · simp [h1]

theorem select_option_interval (a i e : ℕ) (h : a + i ≤ e) :
    complexity_select_option A (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)) * rectangular_polynomial_matrix (Polynomial.X ^ a : A[X]) i e = 1 := by
  ext m n
  erw [Matrix.mul_apply]
  simp only [complexity_select_option, rectangular_polynomial_matrix, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨a + m, by have := m.isLt; omega⟩]
  · simp [Matrix.one_apply, Fin.ext_iff]
  · intro r _ hr
    simp [hr]
  · simp

theorem coefficient_matrix_pow_zero_diag (e : ℕ) : rectangular_polynomial_matrix (Polynomial.X ^ 0 : A[X]) e e = 1 := by
  ext r n
  simp [rectangular_polynomial_matrix, Polynomial.coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

end h_arg_6051

section dedekind_ideal_condition_11

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem monomial_matrix_kernel_eq_bot (a i e : ℕ) (h : a + i ≤ e) :
    ((⊥ : M.Sub (Fin e)).exi_108 (rectangular_polynomial_matrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc ((⊥ : M.Sub (Fin e)).exi_108 (rectangular_polynomial_matrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i))
      ≤ (((⊥ : M.Sub (Fin i)).exi_108
          (complexity_select_option K (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)))).exi_108
          (rectangular_polynomial_matrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) := int_102.Sub.monotone_setoid_comap _ bot_le
    _ = ⊥ := by rw [int_102.Sub.matrix_pullback_comp, select_option_interval a i e h, int_102.Sub.comap_valuation_eq_one_iff_3]

theorem monomial_matrix_image_eq (a i e : ℕ) (h : a + i ≤ e) (S : M.Sub (Fin i)) :
    Fin_101.eta_100 (S.map (rectangular_polynomial_matrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin e)) = Fin_101.eta_100 S := by
  have hl := Fin_101.weight_eq_map_add_inf_ker (rectangular_polynomial_matrix (Polynomial.X ^ a : K[X]) i e) S
  rw [monomial_matrix_kernel_eq_bot a i e h, inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero] at hl
  exact hl.symm

theorem matrix_map_sup_kernel {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι K}
    (ht : ((⊥ : M.Sub κ).exi_108 t : M.Sub ι) = ⊥) (T : M.Sub κ) (K₀ : M.Sub ι) :
    ((T ⊔ K₀.map t).exi_108 t : M.Sub ι) = T.exi_108 t ⊔ K₀ := by
  have hinj : ∀ S : M.Sub ι, ((S.map t).exi_108 t : M.Sub ι) = S := fun S => by
    rw [int_102.Sub.inf_comap_map_eq_sup, ht, sup_bot_eq]
  calc ((T ⊔ K₀.map t).exi_108 t : M.Sub ι)
      = ((((T ⊔ K₀.map t).exi_108 t : M.Sub ι).map t).exi_108 t : M.Sub ι) := (hinj _).symm
    _ = (((T.exi_108 t ⊔ K₀ : M.Sub ι)).map t).exi_108 t := by
        rw [int_102.Sub.map_inf_preimage_eq, int_102.Sub.subspace_correspondence_map_sup, int_102.Sub.map_inf_preimage_eq,
          (inf_sup_assoc_of_le T (int_102.Sub.map_monomial_1 t (le_top : K₀ ≤ ⊤)))]
    _ = T.exi_108 t ⊔ K₀ := hinj _

theorem coefficient_matrix_shift_entry (b i : ℕ) (hb : b ≤ i) :
    ((⊥ : M.Sub (Fin b)).exi_108 (trunc K b i) : M.Sub (Fin i)) =
      (⊤ : M.Sub (Fin (i - b))).map (rectangular_polynomial_matrix (Polynomial.X ^ b : K[X]) (i - b) i) := by
  refine le_antisymm ?_ ?_
  · rw [int_102.Sub.le_iff_pointwise]
    intro x hx
    rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot] at hx
    rw [int_102.Sub.variable_pow_eq_sum_iff_map]
    refine ⟨fun m => x ⟨m + b, by have := m.isLt; omega⟩, by simp, ?_⟩
    funext r
    rw [binary_map_apply_eq_sum]
    simp only [rectangular_polynomial_matrix, ← pow_add, Polynomial.coeff_X_pow]
    by_cases hr : b ≤ (r : ℕ)
    · rw [Finset.sum_eq_single ⟨r - b, by have := r.isLt; omega⟩]
      · rw [ite_eq_left (by dsimp only; omega), one_smul]
        congr 1
        ext
        dsimp only
        omega
      · intro m _ hm
        rw [ite_eq_right, zero_smul]
        intro h'
        apply hm
        ext
        dsimp only
        omega
      · simp
    · rw [Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (by omega), zero_smul]]
      have h0 := congrFun hx ⟨r, by omega⟩
      rw [binary_map_apply_eq_sum, Finset.sum_eq_single r] at h0
      · simpa [trunc] using h0.symm
      · intro m _ hm
        rw [trunc, ite_eq_right, zero_smul]
        intro h'
        exact hm (Fin.ext h'.symm)
      · simp
  · rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.matrix_pullback_comp, trunc_mul_monomial_eq_zero b b i (i - b) le_rfl,
      int_102.Sub.matrix_preimage_zero]

theorem monomial_map_eq_glued_residue (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {q e : ℕ}
    (h : q ≤ e) : (𝔟.exists_glued_residue_data g e).exi_108 (rectangular_polynomial_matrix (Polynomial.X ^ (e - q) : K[X]) q e) = 𝔟.exists_glued_residue_data g q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact 𝔟.monomial_shift_residue hg q n

end dedekind_ideal_condition_11

theorem prime_index_bounds {local_pair_relation b i : ℕ} (h_mem_1178 : b ∣ 2 * local_pair_relation) (hi : i ∈ pair_prime_index_set local_pair_relation b) :
    b ≤ i ∧ i ≤ 2 * local_pair_relation := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
  rw [Finset.mem_Icc] at ht
  refine ⟨Nat.le_mul_of_pos_left b (by omega), ?_⟩
  calc t * b ≤ 2 * local_pair_relation / b * b := Nat.mul_le_mul_right b ht.2
    _ = 2 * local_pair_relation := Nat.div_mul_cancel h_mem_1178

theorem add_gap_le_of_lt {local_pair_relation b i j : ℕ} (hj : j ∈ pair_prime_index_set local_pair_relation b) (hi : i ∈ pair_prime_index_set local_pair_relation b) (h : j < i) :
    j + b ≤ i := by
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
  have hst : s < t := Nat.lt_of_mul_lt_mul_right h
  calc s * b + b = (s + 1) * b := by ring
    _ ≤ t * b := Nat.mul_le_mul_right b hst

end PolynomialMatrixConditions_1

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

open PolynomialMatrixConditions_1 in
theorem model_pair_monomial_map {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation) {B : ℕ → SaturatedSiegelFamilyData A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).polynomial_measure_principle) (v : Fin k) {i : ℕ} (hi : i ∈ pair_prime_index_set F.local_pair_relation b) :
    (((F.model_pair_subobject b B v).exi_108 (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - i)) i (2 * F.local_pair_relation))).map
        (trunc ℚ b i) : A.M.Sub (Fin b)) = (B i).exists_glued_residue_data (F.E.g v) b := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  obtain ⟨pri_105, h_loc_23023⟩ := prime_index_bounds h_mem_1178 hi
  apply le_antisymm
  · have key : F.model_pair_subobject b B v ≤ (B i).exists_glued_residue_data (F.E.g v) (2 * F.local_pair_relation) ⊔
        (((⊥ : A.M.Sub (Fin b)).exi_108 (trunc ℚ b i) : A.M.Sub (Fin i)).map
          (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - i)) i (2 * F.local_pair_relation)) : A.M.Sub (Fin (2 * F.local_pair_relation))) := by
      unfold IntegralNodeData.model_pair_subobject paired_model_subobject
      refine iSup₂_le fun j hj => ?_
      obtain ⟨hbj, h_lt_840⟩ := prime_index_bounds h_mem_1178 hj
      rcases le_or_gt i j with hij | hji
      · refine le_sup_of_le_left ?_
        rw [int_102.Sub.map_le_iff_le_comap_2, monomial_map_eq_glued_residue (B i) hg h_lt_840]
        exact SaturatedSiegelFamilyData.glued_residue_data_le (hB hij) _ _
      · refine le_sup_of_le_right ?_
        have weight_difference_bound := add_gap_le_of_lt hj hi hji
        calc _ ≤ ((⊤ : A.M.Sub (Fin j)).map (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - j)) j (2 * F.local_pair_relation)) :
                A.M.Sub (Fin (2 * F.local_pair_relation))) := int_102.Sub.map_monomial_1 _ le_top
          _ = (((⊤ : A.M.Sub (Fin j)).map (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (i - j)) j i) : A.M.Sub (Fin i)).map
                (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - i)) i (2 * F.local_pair_relation)) : A.M.Sub (Fin (2 * F.local_pair_relation))) := by
              rw [int_102.Sub.ring_map_comp_compatible]
              erw [monomial_coefficient_matrix_mul (2 * F.local_pair_relation - i) (i - j) i j (2 * F.local_pair_relation) (by omega)]
              rw [show 2 * F.local_pair_relation - i + (i - j) = 2 * F.local_pair_relation - j by omega]
          _ ≤ _ := by
              refine int_102.Sub.map_monomial_1 _ ?_
              rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.matrix_pullback_comp]
              erw [trunc_mul_monomial_eq_zero b (i - j) i j (by omega)]
              rw [int_102.Sub.matrix_preimage_zero]
    have hK := matrix_map_sup_kernel (M := A.M)
      (monomial_matrix_kernel_eq_bot (2 * F.local_pair_relation - i) i (2 * F.local_pair_relation) (by omega))
      ((B i).exists_glued_residue_data (F.E.g v) (2 * F.local_pair_relation)) ((⊥ : A.M.Sub (Fin b)).exi_108 (trunc ℚ b i))
    rw [monomial_map_eq_glued_residue (B i) hg h_loc_23023] at hK
    calc _ ≤ ((((B i).exists_glued_residue_data (F.E.g v) i ⊔ (⊥ : A.M.Sub (Fin b)).exi_108 (trunc ℚ b i))).map
            (trunc ℚ b i) : A.M.Sub (Fin b)) :=
          int_102.Sub.map_monomial_1 _ ((int_102.Sub.monotone_setoid_comap _ key).trans hK.le)
      _ ≤ _ := by
          rw [int_102.Sub.subspace_correspondence_map_sup, (B i).map_trunc_residue_data hg pri_105]
          exact sup_le le_rfl (((int_102.Sub.map_le_iff_le_comap_2 (B := ⊥)).2 le_rfl).trans bot_le)
  · rw [← (B i).map_trunc_residue_data hg pri_105]
    refine int_102.Sub.map_monomial_1 _ (int_102.Sub.map_le_iff_le_comap_2.1 ?_)
    unfold IntegralNodeData.model_pair_subobject paired_model_subobject
    exact le_iSup₂_of_le (f := fun j (_ : j ∈ pair_prime_index_set F.local_pair_relation b) =>
      (((B j).exists_glued_residue_data (F.E.g v) j).map (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - j)) j (2 * F.local_pair_relation)) :
        A.M.Sub (Fin (2 * F.local_pair_relation)))) i hi le_rfl

open PolynomialMatrixConditions_1 in
theorem prime_index_sum_bound {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation) {B : ℕ → SaturatedSiegelFamilyData A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).polynomial_measure_principle) (v : Fin k) :
    Fin_101.eta_100 (F.model_pair_subobject b B v) = b * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, (B i).exi_111 := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  have hm : 2 * F.local_pair_relation / b * b = 2 * F.local_pair_relation := Nat.div_mul_cancel h_mem_1178
  have step : ∀ s, s ≤ 2 * F.local_pair_relation / b →
      Fin_101.eta_100 (F.model_pair_subobject b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
        (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - s * b)) (s * b) (2 * F.local_pair_relation)) : A.M.Sub (Fin (2 * F.local_pair_relation))))
        = b * ∑ t ∈ Finset.Icc 1 s, (B (t * b)).exi_111 := by
    intro s
    induction s with
    | zero =>
      intro _
      have denominator_mul_height_le_prod : ∀ j, j = 0 →
          ((⊤ : A.M.Sub (Fin j)).map (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - j)) j (2 * F.local_pair_relation)) :
            A.M.Sub (Fin (2 * F.local_pair_relation))) = ⊥ := by
        rintro j rfl
        have h0 : (⊤ : A.M.Sub (Fin 0)) = ⊥ := by
          ext x
          simp only [int_102.Sub.top_carrier, int_102.Sub.bot_val, Submodule.mem_top, Submodule.mem_bot, true_iff]
          exact Subsingleton.elim _ _
        rw [h0, int_102.Sub.map_bot_1]
      rw [denominator_mul_height_le_prod _ (Nat.zero_mul b), inf_bot_eq, Fin_101.bottom_weight_eq_zero]
      simp
    | succ s ih =>
      intro hs
      have e1 : (s + 1) * b = s * b + b := by ring
      have hi : (s + 1) * b ∈ pair_prime_index_set F.local_pair_relation b :=
        Finset.mem_image.2 ⟨s + 1, Finset.mem_Icc.2 ⟨by omega, hs⟩, rfl⟩
      obtain ⟨pri_105, h_loc_23023⟩ := prime_index_bounds h_mem_1178 hi
      have h_mem_803 : ∀ j, j = s * b →
          F.model_pair_subobject b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - j)) j (2 * F.local_pair_relation)) :
            A.M.Sub (Fin (2 * F.local_pair_relation))) =
          F.model_pair_subobject b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - s * b)) (s * b) (2 * F.local_pair_relation)) : A.M.Sub (Fin (2 * F.local_pair_relation))) := by
        rintro j rfl
        rfl
      have hC : F.model_pair_subobject b B v ⊓ ((⊤ : A.M.Sub (Fin ((s + 1) * b))).map
            (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - (s + 1) * b)) ((s + 1) * b) (2 * F.local_pair_relation)) :
              A.M.Sub (Fin (2 * F.local_pair_relation))) =
          (((F.model_pair_subobject b B v).exi_108 (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - (s + 1) * b)) ((s + 1) * b) (2 * F.local_pair_relation)) :
            A.M.Sub (Fin ((s + 1) * b))).map
            (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - (s + 1) * b)) ((s + 1) * b) (2 * F.local_pair_relation))) := by
        rw [int_102.Sub.map_inf_preimage_eq, inf_comm]
      have e2 : ((((F.model_pair_subobject b B v).exi_108
            (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - (s + 1) * b)) ((s + 1) * b) (2 * F.local_pair_relation)) :
              A.M.Sub (Fin ((s + 1) * b))) ⊓ (⊥ : A.M.Sub (Fin b)).exi_108 (trunc ℚ b ((s + 1) * b))).map
            (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - (s + 1) * b)) ((s + 1) * b) (2 * F.local_pair_relation)) :
              A.M.Sub (Fin (2 * F.local_pair_relation))) =
          F.model_pair_subobject b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - s * b)) (s * b) (2 * F.local_pair_relation)) : A.M.Sub (Fin (2 * F.local_pair_relation))) := by
        rw [coefficient_matrix_shift_entry b _ pri_105, inf_comm, int_102.Sub.map_inf_comap, int_102.Sub.ring_map_comp_compatible]
        erw [monomial_coefficient_matrix_mul (2 * F.local_pair_relation - (s + 1) * b) b ((s + 1) * b) ((s + 1) * b - b) (2 * F.local_pair_relation) (by omega)]
        rw [show 2 * F.local_pair_relation - (s + 1) * b + b = 2 * F.local_pair_relation - ((s + 1) * b - b) by omega, inf_comm]
        exact h_mem_803 _ (by omega)
      rw [hC, monomial_matrix_image_eq _ _ _ (by omega), Fin_101.weight_eq_map_add_inf_ker (trunc ℚ b ((s + 1) * b)),
        F.model_pair_monomial_map hb h_mem_1178 hB hfin v hi, (B _).rank_glued_eq_mul hg b,
        ← monomial_matrix_image_eq (M := A.M) (2 * F.local_pair_relation - (s + 1) * b) ((s + 1) * b) (2 * F.local_pair_relation) (by omega) (_ ⊓ _),
        e2, ih (by omega), Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
      ring
  have h_loc_12449 : ∀ j, j = 2 * F.local_pair_relation →
      F.model_pair_subobject b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - j)) j (2 * F.local_pair_relation)) :
        A.M.Sub (Fin (2 * F.local_pair_relation))) = F.model_pair_subobject b B v := by
    rintro j rfl
    rw [Nat.sub_self]
    erw [coefficient_matrix_pow_zero_diag]
    rw [int_102.Sub.map_one_1, inf_top_eq]
  rw [← h_loc_12449 _ hm, step _ le_rfl, pair_prime_index_set,
    Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h]

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
