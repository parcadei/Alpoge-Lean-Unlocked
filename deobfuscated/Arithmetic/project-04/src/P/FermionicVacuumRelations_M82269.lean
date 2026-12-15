import Mathlib
import P.LogProductRatioLeMatrixBound_M49818
import P.PolynomialNormMulLe_M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.ArithmeticPolynomialSystems

open MvPolynomial residue_matrix_condition_6.G residue_matrix_condition_6.E

lemma pow_le_exp_of_large (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 77 ≤ 2 ^ δ := by
  have hL : 10 ≤ Nat.log 2 δ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hδ)
  have hlt : δ < 2 ^ (Nat.log 2 δ).succ := Nat.lt_pow_succ_log_self (by norm_num) δ
  have hle : 2 ^ Nat.log 2 δ ≤ δ := Nat.pow_log_le_self 2 (by omega)
  have key : ∀ L : ℕ, 10 ≤ L → 77 * (L + 1) ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  calc δ ^ 77 ≤ (2 ^ (Nat.log 2 δ).succ) ^ 77 := Nat.pow_le_pow_left hlt.le 77
    _ = 2 ^ (77 * (Nat.log 2 δ + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 ^ Nat.log 2 δ) := Nat.pow_le_pow_right (by norm_num) (key _ hL)
    _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hle

lemma twice_product_le_exp (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 ^ δ := by
  have h1 : δ ^ 14 + 2 ≤ 2 * δ ^ 14 := by
    have : 2 ≤ δ ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  have h2 : δ ^ 62 + 2 ≤ 2 * δ ^ 62 := by
    have : 2 ≤ δ ^ 62 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  calc 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 * ((2 * δ ^ 14) * (2 * δ ^ 62)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = 8 * δ ^ 76 := by ring
    _ ≤ δ * δ ^ 76 := Nat.mul_le_mul_right _ (by omega)
    _ = δ ^ 77 := by ring
    _ ≤ 2 ^ δ := pow_le_exp_of_large δ hδ

lemma product_le_two_pow_sq (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ ≤ 2 ^ (δ ^ 2) := by
  calc 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ = (2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2))) ^ δ := by
        rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (2 ^ δ) ^ δ := Nat.pow_le_pow_left (twice_product_le_exp δ hδ) δ
    _ = 2 ^ (δ ^ 2) := by rw [← pow_mul, sq]

lemma exp_mul_product_le_exp_sq (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) ≤ 2 ^ (δ ^ 2) := by
  refine le_trans ?_ (product_le_two_pow_sq δ hδ)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_pow]
  exact Nat.le_self_pow (by omega) _

def FermionicVacuumRelations {F : Type} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → LocalScaleSystem) : Prop :=
  z ≤ 10 ∧ (∀ i, (lam i).IsHomogeneous 1 ∧ (mu i).IsHomogeneous 1) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i) ∧
    (∀ i, aeval ξ (lam i) = x i) ∧
    ∀ j : Fin 10, z ≤ j.val → polynomial_variable_condition_1 j (m j) ∧ (m j).totalDegree ≤ δ ∧ aeval ξ (m j) = 0 ∧
      aeval ξ (pderiv j (m j)) ≠ 0

def DeterminantSemiInvariant (z A pair_indexed_matrix : ℕ) (lam mu m : Fin 10 → LocalScaleSystem) : Prop :=
  (∀ i, coefficient_complexity (lam i) ≤ A ∧ coefficient_complexity (mu i) ≤ A) ∧ ∀ j : Fin 10, z ≤ j.val → coefficient_complexity (m j) ≤ pair_indexed_matrix

lemma vacuum_relations_of_polynomial_relations {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → LocalScaleSystem} (h : coordinate_polynomial_relations x z δ ξ lam mu m) : FermionicVacuumRelations x z δ ξ lam mu m := by
  obtain ⟨hz, ⟨hl, hm, hi1, norm_inv_two_mul_i_le_one⟩, hx, hT, wed_100⟩ := h
  exact ⟨hz, fun i => ⟨(hl i).1, (hm i).1⟩, hi1, norm_inv_two_mul_i_le_one, hx, fun j hj =>
    ⟨(hT j hj).1, (hT j hj).2.1, (wed_100 j hj).1, (wed_100 j hj).2⟩⟩

lemma coordinate_relations_of_semi_invariant {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → LocalScaleSystem} (h : FermionicVacuumRelations x z δ ξ lam mu m) (hn : DeterminantSemiInvariant z (2 ^ (δ ^ 2)) (2 ^ (δ ^ 2)) lam mu m) :
    coordinate_polynomial_relations x z δ ξ lam mu m := by
  obtain ⟨hz, hh, hi1, norm_inv_two_mul_i_le_one, hx, hj⟩ := h
  exact ⟨hz, ⟨fun i => ⟨(hh i).1, (hn.1 i).1⟩, fun i => ⟨(hh i).2, (hn.1 i).2⟩, hi1, norm_inv_two_mul_i_le_one⟩, hx,
    fun j h_loc_6635 => ⟨(hj j h_loc_6635).1, (hj j h_loc_6635).2.1, hn.2 j h_loc_6635⟩,
    fun j h_loc_6635 => ⟨(hj j h_loc_6635).2.2.1, (hj j h_loc_6635).2.2.2⟩⟩

lemma bind_coordinate_inverse (h1b : differential_system_valuation_condition) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (triangular_coordinate_shear j c) (finite_polynomial_system_estimate j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma bind_coordinate_substitution (h1b : differential_system_valuation_condition) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (finite_polynomial_system_estimate j c) (triangular_coordinate_shear j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma local_scale_degree_bound {F : Type} [Field F] (h1b : differential_system_valuation_condition) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : LocalScaleSystem) :
    aeval (modified_coordinate_tuple j c ξ) (bind₁ (finite_polynomial_system_estimate j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have e : (fun i => aeval (modified_coordinate_tuple j c ξ) (finite_polynomial_system_estimate j c i)) = ξ := by
    funext i
    have e1 : aeval (modified_coordinate_tuple j c ξ) (finite_polynomial_system_estimate j c i) = aeval ξ (bind₁ (triangular_coordinate_shear j c) (finite_polynomial_system_estimate j c i)) := by
      rw [aeval_bind₁]; rfl
    rw [e1, bind_coordinate_inverse h1b j c b hb i, aeval_X]
  rw [e]

lemma homogeneous_bind_linear_1 (f : Fin 10 → LocalScaleSystem) (hf : ∀ i, (f i).IsHomogeneous 1) (P : LocalScaleSystem) (hP : P.IsHomogeneous 1) :
    (bind₁ f P).IsHomogeneous 1 := by
  have := hP.aeval (g := f) hf
  simpa using this

lemma coordinate_substitution_homogeneous_1 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (finite_polynomial_system_estimate j c i).IsHomogeneous 1 := by
  unfold finite_polynomial_system_estimate
  split_ifs
  · exact (isHomogeneous_X ℤ i).add (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma coordinate_substitution_homogeneous_2 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (triangular_coordinate_shear j c i).IsHomogeneous 1 := by
  unfold triangular_coordinate_shear
  split_ifs
  · exact (isHomogeneous_X ℤ i).sub (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma coordinate_substitution_bound {F : Type} [Field F] (h1b : differential_system_valuation_condition) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → LocalScaleSystem} (h : FermionicVacuumRelations x z δ ξ lam mu m) (eventually_eq_of_equal_invariants : Fin 10) (hj0 : eventually_eq_of_equal_invariants.val < z)
    (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    FermionicVacuumRelations x z δ (modified_coordinate_tuple eventually_eq_of_equal_invariants c ξ) (update_local_scales_1 eventually_eq_of_equal_invariants c lam) (update_local_scales eventually_eq_of_equal_invariants c mu) (update_local_scales_1 eventually_eq_of_equal_invariants c m) := by
  obtain ⟨hz, hh, hi1, norm_inv_two_mul_i_le_one, hx, hj⟩ := h
  refine ⟨hz, fun i => ⟨homogeneous_bind_linear_1 _ (coordinate_substitution_homogeneous_1 eventually_eq_of_equal_invariants c) _ (hh i).1,
    homogeneous_bind_linear_1 _ (fun k => (hh k).2) _ (coordinate_substitution_homogeneous_2 eventually_eq_of_equal_invariants c i)⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [update_local_scales]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (update_local_scales_1 eventually_eq_of_equal_invariants c lam) (mu k)) = finite_polynomial_system_estimate eventually_eq_of_equal_invariants c := by
      funext k
      show bind₁ (fun i' => bind₁ (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c) (lam i')) (mu k) = _
      rw [← bind₁_bind₁, hi1 k, bind₁_X_right]
    rw [e, bind_coordinate_substitution h1b eventually_eq_of_equal_invariants c b hb i]
  · intro i
    simp only [update_local_scales_1]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (update_local_scales eventually_eq_of_equal_invariants c mu) (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c k)) = mu := by
      funext k
      show bind₁ (fun i' => bind₁ mu (triangular_coordinate_shear eventually_eq_of_equal_invariants c i')) (finite_polynomial_system_estimate eventually_eq_of_equal_invariants c k) = mu k
      rw [← bind₁_bind₁, bind_coordinate_inverse h1b eventually_eq_of_equal_invariants c b hb k, bind₁_X_right]
    rw [e, norm_inv_two_mul_i_le_one i]
  · intro i
    simp only [update_local_scales_1]
    rw [local_scale_degree_bound h1b eventually_eq_of_equal_invariants c b hb, hx i]
  · intro j h_loc_6635
    obtain ⟨hL, hd, h0, hp⟩ := hj j h_loc_6635
    have hlt : eventually_eq_of_equal_invariants < j := by rw [Fin.lt_def]; omega
    have E := h1b 10 eventually_eq_of_equal_invariants c b hb (m j)
    refine ⟨⟨(E.2.2.2.2.2.2 j hlt).1 hL.1, ?_⟩, ?_, ?_, ?_⟩
    · simp only [update_local_scales_1]; rw [E.1]; exact hL.2
    · simp only [update_local_scales_1]; rw [E.1]; exact hd
    · simp only [update_local_scales_1]; rw [local_scale_degree_bound h1b eventually_eq_of_equal_invariants c b hb, h0]
    · simp only [update_local_scales_1]; rw [(E.2.2.2.2.2.2 j hlt).2, local_scale_degree_bound h1b eventually_eq_of_equal_invariants c b hb]; exact hp

lemma coefficient_complexity_variable_2 (i : Fin 10) : coefficient_complexity (X i : LocalScaleSystem) = 1 := by
  have := residue_matrix_condition_6.G.WeierstrassCoordinates_2.coefficient_complexity_monomial (σ := Fin 10) (Finsupp.single i 1) 1
  simpa [X] using this

lemma determinant_semi_invariant_comparison {F : Type} [Field F] (h1b : differential_system_valuation_condition) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → LocalScaleSystem} (h : FermionicVacuumRelations x z δ ξ lam mu m) (A pair_indexed_matrix : ℕ) (hA : 1 ≤ A)
    (hn : DeterminantSemiInvariant z A pair_indexed_matrix lam mu m) (eventually_eq_of_equal_invariants : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    DeterminantSemiInvariant z (A * (b + 1)) (pair_indexed_matrix * (b + 1) ^ δ) (update_local_scales_1 eventually_eq_of_equal_invariants c lam) (update_local_scales eventually_eq_of_equal_invariants c mu) (update_local_scales_1 eventually_eq_of_equal_invariants c m) := by
  obtain ⟨hz, hh, hi1, norm_inv_two_mul_i_le_one, hx, hj⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, fun j h_loc_6635 => ?_⟩
  · simp only [update_local_scales_1]
    have E := (h1b 10 eventually_eq_of_equal_invariants c b hb (lam i)).2.2.1
    refine E.trans ?_
    apply Nat.mul_le_mul (hn.1 i).1
    calc (b + 1) ^ (lam i).totalDegree ≤ (b + 1) ^ 1 :=
          Nat.pow_le_pow_right (by omega) (hh i).1.totalDegree_le
      _ = b + 1 := pow_one _
  · simp only [update_local_scales]
    have E := (residue_matrix_condition_6.G.effective_valuation_condition_holds (Fin 10) (Fin 10) (triangular_coordinate_shear eventually_eq_of_equal_invariants c i) mu).1 A hA
      (fun k => (hn.1 k).2)
    refine E.trans ?_
    have hs : coefficient_complexity (triangular_coordinate_shear eventually_eq_of_equal_invariants c i) ≤ b + 1 := by
      have E2 := (h1b 10 eventually_eq_of_equal_invariants c b hb (X i)).2.2.2.1
      rw [bind₁_X_right, coefficient_complexity_variable_2, totalDegree_X, one_mul, pow_one] at E2
      exact E2
    have exists_weighted_homogeneous_monic_relation : A ^ (triangular_coordinate_shear eventually_eq_of_equal_invariants c i).totalDegree ≤ A := by
      calc A ^ (triangular_coordinate_shear eventually_eq_of_equal_invariants c i).totalDegree ≤ A ^ 1 :=
            Nat.pow_le_pow_right hA (coordinate_substitution_homogeneous_2 eventually_eq_of_equal_invariants c i).totalDegree_le
        _ = A := pow_one _
    calc coefficient_complexity (triangular_coordinate_shear eventually_eq_of_equal_invariants c i) * A ^ (triangular_coordinate_shear eventually_eq_of_equal_invariants c i).totalDegree ≤ (b + 1) * A :=
          Nat.mul_le_mul hs exists_weighted_homogeneous_monic_relation
      _ = A * (b + 1) := mul_comm _ _
  · simp only [update_local_scales_1]
    have E := (h1b 10 eventually_eq_of_equal_invariants c b hb (m j)).2.2.1
    refine E.trans ?_
    exact Nat.mul_le_mul (hn.2 j h_loc_6635) (Nat.pow_le_pow_right (by omega) (hj j h_loc_6635).2.1)

lemma determinant_semi_invariant_mono {z A pair_indexed_matrix A' h_arg_9530 : ℕ} {lam mu m : Fin 10 → LocalScaleSystem} (h : DeterminantSemiInvariant z A pair_indexed_matrix lam mu m)
    (hA : A ≤ A') (hB : pair_indexed_matrix ≤ h_arg_9530) : DeterminantSemiInvariant z A' h_arg_9530 lam mu m :=
  ⟨fun i => ⟨(h.1 i).1.trans hA, (h.1 i).2.trans hA⟩, fun j hj => (h.2 j hj).trans hB⟩

end residue_matrix_condition_6.X.ArithmeticPolynomialSystems

namespace residue_matrix_condition_6.X

open MvPolynomial residue_matrix_condition_6.G residue_matrix_condition_6.E

theorem finite_scale_of_polynomial_condition (h1b : differential_system_valuation_condition) : finite_scale_index := by
  intro F _ _ x z δ ξ lam mu m hδ hS hlm hm derivation_coordinate_eq_sum deriv_eq_sub_base_value c1 c2 hj1 hj2 hc1 nor_101
  have hpre := ArithmeticPolynomialSystems.vacuum_relations_of_polynomial_relations hS
  have form_nonneg_of_mem : ArithmeticPolynomialSystems.DeterminantSemiInvariant z (2 ^ δ) (2 ^ δ) lam mu m := ⟨hlm, hm⟩
  have hA : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have h_loc_6312 := ArithmeticPolynomialSystems.coordinate_substitution_bound h1b hpre derivation_coordinate_eq_sum hj1 c1 _ hc1
  have hn1 := ArithmeticPolynomialSystems.determinant_semi_invariant_comparison h1b hpre _ _ hA form_nonneg_of_mem derivation_coordinate_eq_sum c1 _ hc1
  have hA1 : 1 ≤ 2 ^ δ * (δ ^ 14 + 1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_loc_18333 := ArithmeticPolynomialSystems.coordinate_substitution_bound h1b h_loc_6312 deriv_eq_sub_base_value hj2 c2 _ nor_101
  have hn2 := ArithmeticPolynomialSystems.determinant_semi_invariant_comparison h1b h_loc_6312 _ _ hA1 hn1 deriv_eq_sub_base_value c2 _ nor_101
  have bounded_rename_monomial_mul_var := ArithmeticPolynomialSystems.product_le_two_pow_sq δ hδ
  have block_diagonal_adjoint := ArithmeticPolynomialSystems.exp_mul_product_le_exp_sq δ hδ
  have hb1 : 1 ≤ (δ ^ 62 + 2) ^ δ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb2 : 1 ≤ δ ^ 62 + 2 := by omega
  refine ⟨ArithmeticPolynomialSystems.coordinate_relations_of_semi_invariant h_loc_6312 (ArithmeticPolynomialSystems.determinant_semi_invariant_mono hn1 ?_ ?_),
    ArithmeticPolynomialSystems.coordinate_relations_of_semi_invariant h_loc_18333 (ArithmeticPolynomialSystems.determinant_semi_invariant_mono hn2 ?_ ?_)⟩
  · refine le_trans ?_ block_diagonal_adjoint
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) = 2 ^ δ * (δ ^ 14 + 2) * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) := Nat.mul_le_mul_left _ hb2
  · refine le_trans ?_ bounded_rename_monomial_mul_var
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) ^ δ = 2 ^ δ * (δ ^ 14 + 2) ^ δ * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ := Nat.mul_le_mul_left _ hb1
  · refine le_trans (le_of_eq ?_) block_diagonal_adjoint; ring
  · refine le_trans (le_of_eq ?_) bounded_rename_monomial_mul_var; ring

end residue_matrix_condition_6.X
