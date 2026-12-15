module
public import P.SymplecticLevelCondition_M20477
public import P.ExistsAnalyticInverseAdd_M99128

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix MatrixFinset

variable {g : ℕ}

private def BoundedAdjointLattice (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  (∀ j ∉ F, a j = 0 ∧ c j = 0) ∧ valuation_ring_coordinates (Sum.elim a c) ∧ a p % 2 = 1 ∧
    (∀ i, i ≠ p → a i % 2 = 0) ∧ ∀ i, c i % 2 = 0

private lemma BoundedAdjointLattice.bounded_adjoint_lattice_of_block_action {F : Finset (Fin g)} {p : Fin g} {a c a' c' : Fin g → ℤ}
    (h : BoundedAdjointLattice F p a c) {m : symplecticGroup (Fin g) ℤ} (hm : m ∈ integral_symplectic_subgroup_1 g)
    (definable_is_homogeneous : is_symplectic_block_condition F m) (wed_100 : m.1 *ᵥ Sum.elim a c = Sum.elim a' c') :
    BoundedAdjointLattice F p a' c' := by
  obtain ⟨hs, hprim, h1, h2, h3⟩ := h
  have hd : ∀ x, (2 : ℤ) ∣ Sum.elim a' c' x - Sum.elim a c x := fun x => by
    rw [← wed_100]; exact two_dvd_mul_vec_sub_self (congruent_mod_two_of_mem_symplectic_subgroup hm) _ x
  refine ⟨fun j hj => ?_, by rw [← wed_100]; exact hprim.bounded_adjoint_lattice_of_block_action m, ?_, fun i hi => ?_, fun i => ?_⟩
  · have e := definable_is_homogeneous.block_fixes_coordinates_outside (Sum.elim a c) hj
    rw [wed_100] at e
    simp only [Sum.elim_inl, Sum.elim_inr] at e
    exact ⟨e.1.trans (hs j hj).1, e.2.trans (hs j hj).2⟩
  · have e := hd (Sum.inl p)
    simp only [Sum.elim_inl] at e
    omega
  · have e := hd (Sum.inl i)
    simp only [Sum.elim_inl] at e
    have := h2 i hi
    omega
  · have e := hd (Sum.inr i)
    simp only [Sum.elim_inr] at e
    have := h3 i
    omega

private def weighted_valuation_condition (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  ∃ h : symplecticGroup (Fin g) ℤ, h ∈ integral_symplectic_subgroup_1 g ∧ is_symplectic_block_condition F h ∧
    h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0

private def relation_term_degree_1 (p : Fin g) (f : Fin g → ℤ) : ℕ :=
  ∑ i ∈ Finset.univ.erase p, (f i).natAbs

private lemma relation_degree_congr_off_index {p : Fin g} {f f' : Fin g → ℤ} (h : ∀ i, i ≠ p → f' i = f i) :
    relation_term_degree_1 p f' = relation_term_degree_1 p f :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]

private lemma relation_degree_lt {p i : Fin g} {f f' : Fin g → ℤ} (hip : i ≠ p)
    (h : ∀ x, x ≠ i → x ≠ p → f' x = f x) (hi : (f' i).natAbs < (f i).natAbs) :
    relation_term_degree_1 p f' < relation_term_degree_1 p f := by
  refine Finset.sum_lt_sum (fun x hx => ?_) ⟨i, Finset.mem_erase.2 ⟨hip, Finset.mem_univ _⟩, hi⟩
  by_cases hxi : x = i
  · subst hxi; exact hi.le
  · rw [h x hxi (Finset.ne_of_mem_erase hx)]

private lemma exists_even_multiple_reducing_abs (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs < x.natAbs) :
    ∃ k : ℤ, (x + 2 * k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma exists_supported_symplectic_reduction (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) :
    ∀ n₁ n₂ n₃ n₄ : ℕ, ∀ a c : Fin g → ℤ, (a p).natAbs = n₁ → relation_term_degree_1 p c = n₂ →
      (c p).natAbs = n₃ → relation_term_degree_1 p a = n₄ → BoundedAdjointLattice F p a c → weighted_valuation_condition F p a c := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | _ n₁ ih₁ =>
  intro n₂
  induction n₂ using Nat.strong_induction_on with
  | _ n₂ ih₂ =>
  intro n₃
  induction n₃ using Nat.strong_induction_on with
  | _ n₃ h_arg_11709 =>
  intro n₄
  induction n₄ using Nat.strong_induction_on with
  | _ n₄ h_arg_12791 =>
  intro a c hn₁ hn₂ hn₃ hn₄ hA
  subst hn₁ hn₂ hn₃ hn₄
  obtain ⟨hs, hprim, hp1, hpa, hpc⟩ := hA
  have definable_valuation_condition : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ integral_symplectic_subgroup_1 g →
      is_symplectic_block_condition F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' →
      (BoundedAdjointLattice F p a' c' → weighted_valuation_condition F p a' c') → weighted_valuation_condition F p a c := by
    intro m a' c' hm definable_is_homogeneous h_cont_63 hr
    obtain ⟨h, hh, h_loc_3855, h_loc_13423⟩ := hr (BoundedAdjointLattice.bounded_adjoint_lattice_of_block_action ⟨hs, hprim, hp1, hpa, hpc⟩ hm definable_is_homogeneous h_cont_63)
    exact ⟨h * m, mul_mem hh hm, h_loc_3855.mul definable_is_homogeneous, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, h_cont_63, h_loc_13423]⟩
  have hap : a p ≠ 0 := by omega
  by_cases hcp : c p = 0
  swap
  · have eva_108 : (c p).natAbs ≠ (a p).natAbs := by have := hpc p; omega
    rcases lt_or_gt_of_ne eva_108 with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_abs                       (a p) (c p) hcp hlt
      have hlt' : ((a + Pi.single p (2 * k * c p)     : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ _ _ (transvection_mem_integral_symplectic p k) (transvection_symplectic_block         hp k) (shear_mul_vec p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl    rfl h'
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_abs                       (c p) (a p) hap hgt
      have hlt' : ((Pi.single p (2 * k * a p) + c     : Fin g → ℤ) p).natAbs < (c p).natAbs := by
        simpa [add_comm] using hk
      exact step _ _ _ (shear_mem_integral_symplectic p k) (shear_preserves_block         hp k)
        (shear_mul_vec_2 p k a c)
        fun h' => h_arg_11709 _ hlt' _ _ _ rfl (relation_degree_congr_off_index   fun i hi => by simp [hi]) rfl rfl h'
  by_cases hC : ∃ i, i ≠ p ∧ c i ≠ 0
  · obtain ⟨i, hip, hci⟩ := hC
    have h_loc_24406 := definable_valuation_condition i (Or.inr hci)
    have eva_108 : (c i).natAbs ≠ (a p).natAbs := by have := hpc i; omega
    rcases lt_or_gt_of_ne eva_108 with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_abs (a p) (c i) hci hlt
      have hlt' :
          ((a + Pi.single i (2 * k * c p) + Pi.single p (2 * k * c i) : Fin g → ℤ) p).natAbs <
            (a p).natAbs := by simpa [hcp, hip] using hk
      exact step _ _ _ (symplectic_shear_mem_subgroup i p k) (shear_supported_on_block h_loc_24406 hp k) (upper_shear_mul_vec i p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_abs (c i) (a p) hap hgt
      have hlt' : relation_term_degree_1 p (c + Pi.single i (2 * k * a p) + Pi.single p (2 * k * a i)) <
          relation_term_degree_1 p c := relation_degree_lt hip (fun x hxi hxp => by simp [hxi, hxp])
            (by simpa [hip] using hk)
      exact step _ _ _ (symplectic_transvection_mem_subgroup i p k) (transvection_supported_on_block h_loc_24406 hp k)
        (lower_shear_mul_vec i p k a c)
        fun h' => ih₂ _ hlt' _ _ _ _ rfl rfl rfl rfl h'
  push Not at hC
  have hc0 : c = 0 := funext fun i => by
    by_cases hi : i = p
    · subst hi; exact hcp
    · exact hC i hi
  subst hc0
  by_cases hA' : ∃ i, i ≠ p ∧ a i ≠ 0
  · obtain ⟨i, hip, hai⟩ := hA'
    have h_loc_24406 := definable_valuation_condition i (Or.inl hai)
    have eva_108 : (a i).natAbs ≠ (a p).natAbs := by have := hpa i hip; omega
    rcases lt_or_gt_of_ne eva_108 with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_abs (a p) (a i) hai hlt
      have hlt' : ((a + Pi.single p (2 * k * a i) : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ (a + Pi.single p (2 * k * a i)) 0 (transvection_mem_symplectic p i k (Ne.symm hip))
        (transvection_block_condition hp h_loc_24406 k _) (by rw [symplectic_shear_mul_vec_1]; simp)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_abs (a i) (a p) hap hgt
      have hlt' : relation_term_degree_1 p (a + Pi.single i (2 * k * a p)) < relation_term_degree_1 p a :=
        relation_degree_lt hip (fun x hxi _ => by simp [hxi]) (by simpa using hk)
      exact step _ (a + Pi.single i (2 * k * a p)) 0 (transvection_mem_symplectic i p k hip)
        (transvection_block_condition h_loc_24406 hp k _) (by rw [symplectic_shear_mul_vec_1]; simp)
        fun h' => h_arg_12791 _ hlt' _ _ (by simp [Ne.symm hip]) rfl rfl rfl h'
  push Not at hA'
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single p u := ⟨a p, funext fun x => by
    by_cases hx : x = p
    · subst hx; simp
    · simp [hx, hA' x hx]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = p <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · exact ⟨1, one_mem _, symplectic_block_one F, by rw [OneMemClass.coe_one, one_mulVec]⟩
  · refine ⟨symplectic_coordinate_swap p, symplectic_reflection_mem_subgroup p, reflection_supported_on_block hp, ?_⟩
    rw [reflection_mul_vec]
    congr 1
    · funext x; simp [Pi.single_apply]; split_ifs <;> omega
    · simp

private lemma exists_symplectic_block_of_even_coordinates (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) (polynomial_differentiation : ∀ i, a i % 2 = 0)
    (nor_101 : ∀ i, i ≠ p → c i % 2 = 0) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ integral_symplectic_subgroup_1 g ∧ is_symplectic_block_condition F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with h_loc_17124
  have hS : Sᵀ = S := by
    rw [h_loc_17124, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set b : Fin g → ℤ := fun i => a i / 2 with h_arg_12842
  have hab : a = 2 • b := funext fun i => by
    simp only [Pi.smul_apply, h_arg_12842, nsmul_eq_mul, Nat.cast_ofNat]
    have := polynomial_differentiation i
    omega
  set S' : Matrix (Fin g) (Fin g) ℤ := single p p (b ⬝ᵥ c) - (vecMulVec b e + vecMulVec e b)
    with h_arg_2607
  have hS' : S'ᵀ = S' := by
    rw [h_arg_2607, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e b)]
  have hS2 : S = 2 • S' := by
    rw [h_loc_17124, h_arg_2607, hab, smul_dotProduct]
    ext x y
    simp [vecMulVec_apply, single_apply]
    split_ifs <;> ring
  set d : Fin g → ℤ := c - e with h_arg_3825
  have hd : d p = 0 := by simp [h_arg_3825, he, hcp]
  have h_diff_20 : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, h_diff_20]; abel
  have hU : matrix_congruence_condition_2 2 (1 + vecMulVec e d) := congruent_two_iff_dvd_sub_identity.2 fun x y => by
    simp only [add_sub_cancel_left, vecMulVec_apply]
    apply Dvd.dvd.mul_left
    by_cases hy : y = p
    · subst hy; simp [hd]
    · have := nor_101 y hy
      simp [h_arg_3825, he, hy]
      omega
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [h_loc_17124, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨symplectic_diagonal_block _ _ hUV * symplectic_symmetric_shear S hS,
    mul_mem (block_diagonal_mem_congruence_subgroup _ _ _ hU) (even_symmetric_shear_mem_group _ S' _ hS' hS2), ?_, ?_, ?_⟩
  · intro j hj
    have h_le_639 : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [h_arg_3825, he, (hs j hj).2, Ne.symm h_le_639]
    have h_loc_8463 : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [h_loc_17124, he, h_le_639, Ne.symm h_le_639, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplectic_shear_mul_vec, reindex_block_diagonal_mul_vec]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplectic_shear_mul_vec, h_loc_8463,
        reindex_block_diagonal_mul_vec]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm h_le_639, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplectic_shear_mul_vec, reindex_block_diagonal_mul_vec]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplectic_shear_mul_vec, hSc, reindex_block_diagonal_mul_vec]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, h_arg_3825, hcp, Pi.single_apply]

private lemma matrix_congruence_condition_2.entry_sub_identity_mod_two {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : matrix_congruence_condition_2 2 M) (x y : ι) : (M x y - if x = y then 1 else 0) % 2 = 0 := by
  have := congruent_two_iff_dvd_sub_identity.1 hM x y
  simp only [Matrix.sub_apply, one_apply] at this
  omega

private lemma exists_symplectic_block_reduction (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : is_symplectic_block_condition F γ) (h_loc_22332 : matrix_congruence_condition_2 2 γ.1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ integral_symplectic_subgroup_1 g ∧ is_symplectic_block_condition F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with wed_100
  have intermediate_field_valuation_condition_holds_3 : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, wed_100, mul_vec_left_basis,
      symplectic_row_of_fixed_column_1 γ j (hγ j hj).1, symplectic_row_of_fixed_column γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : valuation_ring_coordinates (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, wed_100]
    refine valuation_ring_coordinates.bounded_adjoint_lattice_of_block_action (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  have hadm : BoundedAdjointLattice F p (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    refine ⟨intermediate_field_valuation_condition_holds_3, hprim, ?_, fun i hi => ?_, fun i => ?_⟩
    · have h0 := h_loc_22332.entry_sub_identity_mod_two (Sum.inl p) (Sum.inl p)
      simp only [↓reduceIte] at h0
      simp only [Function.comp_apply, wed_100, mul_vec_left_basis]
      omega
    · have h0 := h_loc_22332.entry_sub_identity_mod_two (Sum.inl i) (Sum.inl p)
      simp only [Sum.inl.injEq, hi, ↓reduceIte] at h0
      simp only [Function.comp_apply, wed_100, mul_vec_left_basis]
      omega
    · have h0 := h_loc_22332.entry_sub_identity_mod_two (Sum.inr i) (Sum.inl p)
      simp only [reduceCtorEq, ↓reduceIte] at h0
      simp only [Function.comp_apply, wed_100, mul_vec_left_basis]
      omega
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := exists_supported_symplectic_reduction F p hp _ _ _ _ _ _ rfl rfl rfl rfl hadm
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← wed_100, hv₁]
  have h_loc_19958 : is_symplectic_block_condition F δ := hF₁.mul hγ
  have hδ2 : matrix_congruence_condition_2 2 δ.1 := by
    rw [hδ, MulMemClass.coe_mul]
    exact matrix_congruence_mod_two_mul (congruent_mod_two_of_mem_symplectic_subgroup hh₁) h_loc_22332
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have hlo_119 : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, mul_vec_right_single,
      symplectic_row_of_fixed_column_1 δ j (h_loc_19958 j hj).1, symplectic_row_of_fixed_column δ j (h_loc_19958 j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, mul_vec_right_single, symplectic_row_of_fixed_column_1 δ p hδ₁]
    simp [J]
  have hwa : ∀ i, (w ∘ Sum.inl) i % 2 = 0 := fun i => by
    have h0 := hδ2.entry_sub_identity_mod_two (Sum.inl i) (Sum.inr p)
    simp only [reduceCtorEq, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, mul_vec_right_single]
    omega
  have hwc : ∀ i, i ≠ p → (w ∘ Sum.inr) i % 2 = 0 := fun i hi => by
    have h0 := hδ2.entry_sub_identity_mod_two (Sum.inr i) (Sum.inr p)
    simp only [Sum.inr.injEq, hi, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, mul_vec_right_single]
    omega
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := exists_symplectic_block_of_even_coordinates F p hp _ _ hlo_119 hwp hwa hwc
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma block_congruence_mem_subgroup (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, is_symplectic_block_condition F γ → matrix_congruence_condition_2 2 γ.1 →
      γ ∈ integral_symplectic_subgroup_1 g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ _
    have h_loc_14981 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [mul_vec_left_basis, sum_elim_single_zero] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [mul_vec_right_single, sum_elim_zero_single] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [h_loc_14981]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ h_loc_22332
    obtain ⟨h, hh, h_loc_3855, h₁, h₂⟩ :=
      exists_symplectic_block_reduction _ p (Finset.mem_insert_self p F) γ hγ h_loc_22332
    have hF : is_symplectic_block_condition F (h * γ) := by
      intro j hj
      by_cases h_le_639 : j = p
      · subst h_le_639; exact ⟨h₁, h₂⟩
      · exact (h_loc_3855.mul hγ) j (by simp [h_le_639, hj])
    have hc : matrix_congruence_condition_2 2 (h * γ).1 := by
      rw [MulMemClass.coe_mul]
      exact matrix_congruence_mod_two_mul (congruent_mod_two_of_mem_symplectic_subgroup hh) h_loc_22332
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF hc)

theorem modular_matrix_condition_holds_1 : symplectic_level_two_generation := by
  intro g γ hγ h2
  exact matrix_mem_closure_of_subgroup_mem (γ := ⟨γ, hγ⟩)
    (block_congruence_mem_subgroup Finset.univ ⟨γ, hγ⟩
      (fun j hj => absurd (Finset.mem_univ j) hj) h2)

end w_arith.AbelianHeights_1
