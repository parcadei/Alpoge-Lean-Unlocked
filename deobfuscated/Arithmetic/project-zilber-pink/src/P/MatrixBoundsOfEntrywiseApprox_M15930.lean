import P.ExistsIterateStablePrimeSubset_M64119

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix Polynomial finite_scale_index.L
section
variable {n : ℕ} {Lt : IntegralLieBracket n} {F : Type} [Field F] [CharZero F] {h : complex_coordinate_condition n F}
variable (Lt h) in
abbrev matrix_approximation_polynomial_condition : Prop := ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0
omit [CharZero F] in
theorem aeval_x_sub_int_mul_vec (S : transform_compatible n F) (i : ℤ) (v : complex_coordinate_condition n F) : aeval S (X - C i : ℤ[X]) *ᵥ v = S *ᵥ v - (i : F) • v := by
  rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
omit [CharZero F] in
theorem matrix_approximation_polynomial_condition.local_bound_matrix_image (z : matrix_approximation_polynomial_condition Lt h) {W : Submodule F (complex_coordinate_condition n F)} (w : ∀ v ∈ W, ad Lt F h *ᵥ v ∈ W)
    (k : ∀ i : ℤ, i ≠ 0 → ∀ v ∈ W, ad Lt F h *ᵥ v = (i : F) • v → v = 0) : ∀ v ∈ W, ad Lt F h *ᵥ v = 0 := fun v m => by
  classical
  obtain ⟨t, z⟩ := z
  have a : ∀ s : Finset ℤ, 0 ∉ s → ∀ v ∈ W, aeval (ad Lt F h) (∏ i ∈ s, (X - C i : ℤ[X])) *ᵥ v = 0 → v = 0 := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | insert i s b ih =>
      intro c v m e
      rw [Finset.mem_insert, not_or] at c
      rw [Finset.prod_insert b, mul_comm, map_mul, ← mulVec_mulVec, aeval_x_sub_int_mul_vec] at e
      exact k i (Ne.symm c.1) v m (sub_eq_zero.1 (ih c.2 _ (W.sub_mem (w v m) (W.smul_mem _ m)) e))
  refine a (t.erase 0) (Finset.notMem_erase _ _) _ (w v m) ?_
  obtain ⟨r, hr⟩ := Finset.prod_dvd_prod_of_subset _ _ (fun i => (X - C i : ℤ[X])) (Finset.subset_insert_iff.2 (subset_refl (t.erase 0)))
  rw [Finset.prod_insert (Finset.notMem_erase _ _), map_zero, sub_zero, mul_comm] at hr
  have := congrArg (aeval (ad Lt F h)) hr
  rw [map_mul, map_mul, z, aeval_X] at this
  rw [mulVec_mulVec, this, Matrix.zero_mul, zero_mulVec]
theorem matrix_approximation_polynomial_condition.is_semisimple_ad_of_commuting (z : matrix_approximation_polynomial_condition Lt h) : rel_101 (ad Lt F h) := by
  obtain ⟨t, z⟩ := z
  refine ((separable_prod_X_sub_C_iff' (f := (Int.cast : ℤ → F)) (s := t)).2 fun _ _ _ _ e => Int.cast_injective e).of_dvd
    (minpoly.dvd _ _ ?_)
  rw [← z, ← aeval_map_algebraMap F _ (∏ i ∈ t, (X - C i : ℤ[X])), Polynomial.map_prod]
  simp
theorem rel_101.exists_spanning_families_of_power_bound {g z : transform_compatible n F} (s : rel_101 g) (m : z ∈ Algebra.adjoin F {g}) : rel_101 z := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨f, (rfl : aeval g f = z)⟩ := m
  rw [witness_iff_semisimple, ← aeval_algHom_apply]
  exact (witness_iff_semisimple.1 s).aeval f
theorem matrix_approximation_polynomial_condition.exists_integer_basis_of_coeff_bound (z : matrix_approximation_polynomial_condition Lt h) : ∃ (P : transform_compatible n F) (w : Fin n → ℤ), IsUnit P ∧ ∀ a, ad Lt F h *ᵥ P.col a = (w a : F) • P.col a := by
  obtain ⟨ι, s, -, e, li⟩ := exists_linearIndependent' F fun x : {x : ℤ × complex_coordinate_condition n F // ad Lt F h *ᵥ x.2 = (x.1 : F) • x.2} => x.1.2
  haveI := li.finite
  haveI := Fintype.ofFinite ι
  have c : Fintype.card ι = n := by
    rw [← finrank_span_eq_card li, e.trans (eq_top_iff.2 fun x _ => mem_of_smul_closed z _
      (fun i x a => Submodule.subset_span (by exact ⟨⟨(i, x), a⟩, rfl⟩)) x), finrank_top, Module.finrank_fin_fun]
  let g := (Fintype.equivFinOfCardEq c).symm
  exact ⟨.of fun i j => (s (g j)).1.2 i, fun j => (s (g j)).1.1, linearIndependent_cols_iff_isUnit.1 (li.comp g g.injective),
    fun a => (s (g a)).2⟩
omit [CharZero F] in
theorem mul_eq_mul_diagonal_of_eigenvectors {P A : transform_compatible n F} {d : Fin n → F} (e : ∀ a, A *ᵥ P.col a = d a • P.col a) : A * P = P * diagonal d :=
  Matrix.ext fun i j => (congrFun (e j) i).trans (by rw [mul_diagonal, mul_comm]; rfl)
omit [CharZero F] in
theorem matrix_ext_of_unit_columns {P A B : transform_compatible n F} (u : IsUnit P) (e : ∀ a, A *ᵥ P.col a = B *ᵥ P.col a) : A = B :=
  u.mul_right_cancel (Matrix.ext fun i j => congrFun (e j) i)
theorem exists_bounded_span_witness (n : ℕ) : ∃ c : ℕ, ∀ w : Fin n → ℤ, ∃ w' : Fin n → ℤ, (∀ a, |w' a| ≤ c) ∧ ∀ a b d, w a + w b = w d ↔ w' a + w' b = w' d := by
  let f : (Fin n → ℤ) → Fin n → Fin n → Fin n → Prop := fun w a b d => w a + w b = w d
  obtain ⟨c, hc⟩ := Finite.exists_le fun x : (Fin n → Fin n → Fin n → Prop) × Fin n => (Function.invFun f x.1 x.2).natAbs
  exact ⟨c, fun w => ⟨Function.invFun f (f w), fun a => by rw [Int.abs_eq_natAbs]; exact_mod_cast hc (f w, a),
    fun a b d => (congrFun (congrFun (congrFun (Function.invFun_eq (f := f) ⟨w, rfl⟩) a) b) d).to_iff.symm⟩⟩
theorem eigenvector_iff_support_weight {P A : transform_compatible n F} (u : IsUnit P) {w : Fin n → ℤ} (e : A * P = P * diagonal fun a => (w a : F)) (i : ℤ) (v : complex_coordinate_condition n F) :
    A *ᵥ v = (i : F) • v ↔ ∀ a, (P⁻¹ *ᵥ v) a ≠ 0 → w a = i := by
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 u v
  rw [mulVec_mulVec, mulVec_mulVec, (matrix_local_condition_inv u).2, one_mulVec, e, ← mulVec_mulVec, ← mulVec_smul,
    (mulVec_injective_iff_isUnit.2 u).eq_iff, funext_iff]
  refine forall_congr' fun a => ?_
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_eq_mul_right_iff, Int.cast_inj, or_iff_not_imp_right]
theorem exists_bounded_adjoint_weights (n : ℕ) : ∃ c : ℕ, ∀ (Lt : IntegralLieBracket n) (F : Type) [Field F] [CharZero F] h, (scaled_mul_mem_filtration Lt ℚ).det ≠ 0 → matrix_approximation_polynomial_condition Lt h → ∃ h', matrix_approximation_polynomial_condition Lt h' ∧
    (∀ (i : ℤ) x, x ≠ 0 → ad Lt F h' *ᵥ x = (i : F) • x → |i| ≤ c) ∧ ∀ x, ad Lt F h *ᵥ x = 0 ↔ ad Lt F h' *ᵥ x = 0 := by
  obtain ⟨c, hc⟩ := exists_bounded_span_witness n
  refine ⟨c, fun Lt F _ _ h u z => ?_⟩
  obtain ⟨P, w, h_le_5781, e⟩ := z.exists_integer_basis_of_coeff_bound
  obtain ⟨w', b, k⟩ := hc w
  obtain ⟨δ, e1⟩ : ∃ δ, δ * P = P * diagonal fun a => (w' a : F) := ⟨_ * P⁻¹, by rw [Matrix.mul_assoc, (matrix_local_condition_inv h_le_5781).2, Matrix.mul_one]⟩
  have e2 : ∀ a, δ *ᵥ P.col a = (w' a : F) • P.col a := fun a => funext fun i =>
    (congrFun (congrFun e1 i) a).trans (by rw [mul_diagonal, mul_comm]; rfl)
  have spe_100 : ∀ a, ad Lt F (δ *ᵥ P.col a) = δ * ad Lt F (P.col a) - ad Lt F (P.col a) * δ := fun a => matrix_ext_of_unit_columns h_le_5781 fun a' => by
    have := (eigenvector_iff_support_weight h_le_5781 e1 (w' a + w' a') _).2 fun d m => ((k a a' d).1 ((eigenvector_iff_support_weight h_le_5781 (mul_eq_mul_diagonal_of_eigenvectors e) (w a + w a')
      (ad Lt F (P.col a) *ᵥ P.col a')).1 (by
        rw [L.exists_section_derivative_matrix, e, e, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]) d m).symm).symm
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, e2, e2, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, Int.cast_add, add_smul,
      add_sub_cancel_right]
  obtain ⟨h', rfl⟩ := growth_subalgebra.coordinate_relation_set.paired_bounds_of_parity_reduction (L := Lt) (trace_form_det_ne_zero_of_rat u) (δ := δ) fun x => by
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 h_le_5781 x
    rw [show P *ᵥ x = ∑ a, x a • P.col a from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    simp only [mulVec_sum, mulVec_smul, ad_sum_1, ad_smul_of_comm_ring, spe_100, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib]
  refine ⟨h', ⟨Finset.univ.image w', matrix_ext_of_unit_columns h_le_5781 fun a => ?_⟩, fun i x x0 a => ?_, fun x => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_image_of_mem w' (Finset.mem_univ a)), map_mul, ← mulVec_mulVec, aeval_x_sub_int_mul_vec, e2, sub_self,
      mulVec_zero, zero_mulVec]
  · obtain ⟨d, m⟩ := Function.ne_iff.1 (show P⁻¹ *ᵥ x ≠ 0 from fun f => x0 (by
      rw [← one_mulVec x, ← (matrix_local_condition_inv h_le_5781).1, ← mulVec_mulVec, f, mulVec_zero]))
    exact (eigenvector_iff_support_weight h_le_5781 e1 i x).1 a d m ▸ b d
  · have t1 := eigenvector_iff_support_weight h_le_5781 (mul_eq_mul_diagonal_of_eigenvectors e) 0 x
    have t2 := eigenvector_iff_support_weight h_le_5781 e1 0 x
    rw [Int.cast_zero, zero_smul] at t1 t2
    rw [t1, t2]
    exact forall₂_congr fun a _ => by have := k a a a; omega
end
section
variable {n l : ℕ} [hl : Fact l.Prime] {Lt : IntegralLieBracket n} {h : complex_coordinate_condition n ℚ_[l]}
theorem matrix_approximation_polynomial_condition.norm_sq_mul_pow_le_sum_of_squares (z : matrix_approximation_polynomial_condition Lt h) : ∃ r, 0 ≤ r ∧ ∀ A : transform_compatible n ℚ_[l], (∀ (i : ℤ) x, x ≠ 0 → ad Lt _ h *ᵥ x = (i : ℚ_[l]) • x →
    ∃ c : ℚ_[l], ‖c‖ ≤ 1 ∧ A *ᵥ x = c • x) → matrix_radius_condition r A := by
  obtain ⟨P, w, u, e⟩ := z.exists_integer_basis_of_coeff_bound
  obtain ⟨r, tendsto_inv_pow_at_top_zero, a⟩ := exists_pos_matrix_radius P
  obtain ⟨s, s0, b⟩ := exists_pos_matrix_radius P⁻¹
  refine ⟨r * 1 * s, by positivity, fun A k => ?_⟩
  choose d d1 d2 using fun a => k _ _ ((linearIndependent_cols_iff_isUnit.2 u).ne_zero a) (e a)
  rw [← Matrix.mul_one A, ← (matrix_local_condition_inv u).1, ← Matrix.mul_assoc, mul_eq_mul_diagonal_of_eigenvectors d2]
  refine (a.mul (fun i j => ?_) tendsto_inv_pow_at_top_zero.le one_pos.le).mul b (by positivity) s0.le
  rw [diagonal_apply]
  split_ifs
  exacts [d1 i, norm_zero.trans_le one_pos.le]
theorem bounded_pow_mul_vec_of_unipotent {A : transform_compatible n ℚ_[l]} (j : ℕ) : ∀ v, (A - 1) ^ j *ᵥ v = 0 → ∃ r, ∀ m : ℕ, ‖A ^ m *ᵥ v‖ ≤ r := by
  induction j with
  | zero => exact fun v e => ⟨0, fun m => by rw [show v = 0 by simpa using e]; simp⟩
  | succ j ih =>
    intro v e
    obtain ⟨r, hr⟩ := ih ((A - 1) *ᵥ v) (by rwa [mulVec_mulVec, ← pow_succ])
    refine ⟨max ‖v‖ r, fun m => ?_⟩
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show A ^ (m + 1) = A ^ m + A ^ m * (A - 1) by rw [pow_succ]; noncomm_ring, add_mulVec, ← mulVec_mulVec]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ((hr m).trans (le_max_right _ _)))
def Cone (e : Fin n → ℤ) (v : complex_coordinate_condition n ℚ_[l]) : Prop := ∃ a, e a < 0 ∧ ‖v‖ ≤ ‖v a‖
variable {e : Fin n → ℤ} {v : complex_coordinate_condition n ℚ_[l]} {κ κ' : transform_compatible n ℚ_[l]}
theorem Cone.mab_100 (c : Cone e v) (k : matrix_radius_condition ‖(l : ℚ_[l])‖ (κ - 1)) : Cone e (κ *ᵥ v) ∧ ‖v‖ ≤ ‖κ *ᵥ v‖ := by
  obtain ⟨a, b, c⟩ := c
  have r1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have h1 := (norm_le_pi_norm _ a).trans (k.exi_110 (norm_nonneg _) v)
  have h2 := norm_sub_le_of_ultrametric ((κ *ᵥ v) a) (((κ - 1) *ᵥ v) a)
  rw [show (κ *ᵥ v) a - ((κ - 1) *ᵥ v) a = v a by simp [sub_mulVec]] at h2
  have h3 : ‖v‖ ≤ ‖(κ *ᵥ v) a‖ := (le_max_iff.1 (c.trans h2)).elim id fun f => by
    nlinarith [norm_nonneg v, norm_nonneg ((κ *ᵥ v) a)]
  exact ⟨⟨a, b, (((k.int r1.le).exi_110 one_pos.le v).trans_eq (one_mul _)).trans h3⟩, h3.trans (norm_le_pi_norm _ a)⟩
theorem Cone.coefficient_bound_of_algebraic_independence (c : Cone e v) : Cone e ((diagonal fun a => (l : ℚ_[l]) ^ e a) *ᵥ v) ∧
    l * ‖v‖ ≤ ‖(diagonal fun a => (l : ℚ_[l]) ^ e a) *ᵥ v‖ := by
  obtain ⟨a, b, c⟩ := c
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 hl.out.one_lt
  have f : ∀ a, ‖((diagonal fun a => (l : ℚ_[l]) ^ e a) *ᵥ v) a‖ = (l : ℝ) ^ (-e a) * ‖v a‖ := fun a => by
    rw [mulVec_diagonal, norm_mul, Padic.norm_p_zpow]
  have h1 : l * ‖v‖ ≤ ‖((diagonal fun a => (l : ℚ_[l]) ^ e a) *ᵥ v) a‖ := (f a).symm ▸ mul_le_mul
    ((zpow_one (l : ℝ)).ge.trans (zpow_le_zpow_right₀ l1.le (by omega))) c (norm_nonneg _) (by positivity)
  refine ⟨?_, h1.trans (norm_le_pi_norm _ a)⟩
  haveI : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨a', h2⟩ := Finite.exists_max fun a => ‖((diagonal fun a => (l : ℚ_[l]) ^ e a) *ᵥ v) a‖
  have h3 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h2
  by_cases g : e a' < 0
  · exact ⟨a', g, h3⟩
  · refine ⟨a, b, h3.trans (((f a').trans_le ?_).trans h1)⟩
    exact mul_le_mul ((zpow_le_one_of_nonpos₀ l1.le (by omega)).trans l1.le) (norm_le_pi_norm v a') (norm_nonneg _) (by positivity)
theorem Cone.exists_bounded_local_ideal_expansion {A : transform_compatible n ℚ_[l]} (c : Cone e v) (s : ∀ v, Cone e v → Cone e (A *ᵥ v) ∧ l * ‖v‖ ≤ ‖A *ᵥ v‖) {k j : ℕ} (com_109 : 0 < k)
    (z : (A ^ k - 1) ^ j *ᵥ v = 0) : v = 0 := by
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 hl.out.one_lt
  have a : ∀ m : ℕ, Cone e (A ^ m *ᵥ v) ∧ l ^ m * ‖v‖ ≤ ‖A ^ m *ᵥ v‖ := fun m => by
    induction m with
    | zero => simpa using c
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact ⟨(s _ ih.1).1, (mul_le_mul_of_nonneg_left ih.2 l.cast_nonneg).trans (s _ ih.1).2⟩
  obtain ⟨r, hr⟩ := bounded_pow_mul_vec_of_unipotent j v z
  refine jacobian_power_relation_specialization (r := r) fun m => ?_
  rw [Padic.norm_p, inv_pow, le_mul_inv_iff₀ (by positivity), mul_comm]
  exact ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ l1.le (Nat.le_mul_of_pos_left m com_109)) (norm_nonneg _)).trans
    (a (k * m)).2).trans (pow_mul A k m ▸ hr m)
theorem hyp (k : matrix_radius_condition ‖(l : ℚ_[l])‖ (κ - 1)) (k' : matrix_radius_condition ‖(l : ℚ_[l])‖ (κ' - 1)) (i : κ' * κ = 1) {m j : ℕ} (m0 : 0 < m)
    (z : (((diagonal fun a => (l : ℚ_[l]) ^ e a) * κ) ^ m - 1) ^ j *ᵥ v = 0) (o : ∀ a, e a = 0 → v a = 0) : v = 0 := by
  by_contra v0
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 v0
  haveI : Nonempty (Fin n) := ⟨a₀⟩
  obtain ⟨a, h2⟩ := Finite.exists_max fun a => ‖v a‖
  have h3 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h2
  rcases lt_trichotomy (e a) 0 with f | f | f
  · refine v0 (Cone.exists_bounded_local_ideal_expansion ⟨a, f, h3⟩ (fun v c => ?_) m0 z)
    rw [← mulVec_mulVec]
    exact ⟨(c.mab_100 k).1.coefficient_bound_of_algebraic_independence.1, (mul_le_mul_of_nonneg_left (c.mab_100 k).2 l.cast_nonneg).trans (c.mab_100 k).1.coefficient_bound_of_algebraic_independence.2⟩
  · exact v0 (norm_le_zero_iff.1 (h3.trans_eq (by rw [o a f, norm_zero])))
  · refine v0 (Cone.exists_bounded_local_ideal_expansion (e := -e) (j := j) (A := κ' * diagonal fun a => (l : ℚ_[l]) ^ (-e) a) ⟨a, neg_neg_of_pos f, h3⟩
      (fun v c => by rw [← mulVec_mulVec]; exact ⟨(c.coefficient_bound_of_algebraic_independence.1.mab_100 k').1, c.coefficient_bound_of_algebraic_independence.2.trans (c.coefficient_bound_of_algebraic_independence.1.mab_100 k').2⟩) m0 ?_)
    have t : (κ' * diagonal fun a => (l : ℚ_[l]) ^ (-e) a) * ((diagonal fun a => (l : ℚ_[l]) ^ e a) * κ) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ κ, diagonal_mul_diagonal]
      simp [Nat.cast_ne_zero.2 hl.out.ne_zero, zpow_ne_zero, i]
    generalize (κ' * diagonal fun a => (l : ℚ_[l]) ^ (-e) a) = A, (diagonal fun a => (l : ℚ_[l]) ^ e a) * κ = B at t z
    have c : Commute A B := t.trans (mul_eq_one_comm.1 t).symm
    rw [show A ^ m - 1 = -A ^ m * (B ^ m - 1) by rw [neg_mul, mul_sub, ← c.mul_pow, t, one_pow, mul_one, neg_sub],
      ((c.pow_pow m m).sub_right (.one_right _)).neg_left.mul_pow, ← mulVec_mulVec, z, mulVec_zero]
end

end finite_scale_index.RankedValueSpace
