module

public import P.AffineRatioCover_M31523

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open Fintype (card)

private theorem val_eq_hom {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) (y : z.A) :
    z.val y = z.φ y := by
  simp [w_arith.V.FieldValuedPoint.val]

private theorem matrix_map_subtype_val_eq {K F α β : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)
    (P : Matrix α β z.A) : (P.map z.A.subtype).map z.val = P.map z.φ := by
  ext i k
  exact val_eq_hom z (P i k)

private theorem map_matrix_mul_3 {K F α β γ : Type} [Field K] [Field F] [Fintype β]
    (z : w_arith.V.FieldValuedPoint K F) (M : Matrix α β K) (N : Matrix β γ K) (hM : ∀ i k, M i k ∈ z.A)
    (hN : ∀ k l, N k l ∈ z.A) :
    (M * N).map z.val = M.map z.val * N.map z.val := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α β z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  obtain ⟨N', rfl⟩ : ∃ N' : Matrix β γ z.A, N'.map z.A.subtype = N :=
    ⟨Matrix.of fun i k => ⟨N i k, hN i k⟩, rfl⟩
  rw [← Matrix.map_mul, matrix_map_subtype_val_eq, matrix_map_subtype_val_eq, matrix_map_subtype_val_eq, Matrix.map_mul]

private theorem det_mem_and_map_1 {K F α : Type} [Field K] [Field F] [Fintype α] [DecidableEq α]
    (z : w_arith.V.FieldValuedPoint K F) (M : Matrix α α K) (hM : ∀ i k, M i k ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α α z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  have h1 : (M'.map z.A.subtype).det = z.A.subtype M'.det := (RingHom.map_det _ _).symm
  rw [h1, matrix_map_subtype_val_eq]
  exact (val_eq_hom z _).trans (RingHom.map_det _ _)

private theorem valuation_algebra_map_pow_1 {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) (c : ℤ) :
    z.val (c : K) = c := by
  have h := val_eq_hom z (c : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem place_val_zero {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) :
    z.val (0 : K) = 0 := by
  simpa using valuation_algebra_map_pow_1 z 0

private theorem val_add_int {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {x : K}
    (hx : x ∈ z.A) (c : ℤ) : z.val (x + c) = z.val x + c := by
  have h := val_eq_hom z (⟨x, hx⟩ + c)
  rw [map_add, map_intCast, ← val_eq_hom z ⟨x, hx⟩] at h
  simpa using h

private theorem coefficient_height_add_le_2 {σ : Type} (P R : MvPolynomial σ ℤ) :
    coefficient_height (P + R) ≤ coefficient_height P + coefficient_height R := by
  classical
  unfold coefficient_height
  calc ∑ d ∈ (P + R).support, ((P + R).coeff d).natAbs
      ≤ ∑ d ∈ P.support ∪ R.support, ((P + R).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ d ∈ P.support ∪ R.support, ((P.coeff d).natAbs + (R.coeff d).natAbs) :=
        Finset.sum_le_sum fun d _ => by simpa using Int.natAbs_add_le (P.coeff d) (R.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]
        · refine (Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]

private theorem coefficient_height_sum_le {σ τ : Type} (s : Finset τ) (P : τ → MvPolynomial σ ℤ) :
    coefficient_height (∑ t ∈ s, P t) ≤ ∑ t ∈ s, coefficient_height (P t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [coefficient_height]
  · intro t s ht ih
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (coefficient_height_add_le_2 _ _).trans (Nat.add_le_add_left ih _)

private theorem coefficient_height_monomial_le {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    coefficient_height (MvPolynomial.monomial d c) ≤ c.natAbs := by
  classical
  unfold coefficient_height
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial]
    simp [hc]

private theorem coefficient_height_const_mul_var {σ : Type} (i : σ) (c : ℤ) :
    coefficient_height (MvPolynomial.C c * MvPolynomial.X i) ≤ c.natAbs := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.C_mul_X_pow_eq_monomial]
  exact coefficient_height_monomial_le _ _

private theorem coefficient_height_mul_variables_le_one {σ : Type} (i k : σ) :
    coefficient_height (MvPolynomial.X i * MvPolynomial.X k : MvPolynomial σ ℤ) ≤ 1 := by
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  exact coefficient_height_monomial_le _ _

private theorem coefficient_height_nat_cast {σ : Type} (c : ℤ) :
    coefficient_height (MvPolynomial.C c : MvPolynomial σ ℤ) ≤ c.natAbs := by
  rw [MvPolynomial.C_apply]
  exact coefficient_height_monomial_le _ _

private theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem two_pow_le_pow_size {t L X : ℕ} (ht : t ≤ L) (hX : 2 ≤ X) : 2 ^ t ≤ X ^ size L := by
  have h1 : L ≤ size L := by
    unfold size
    exact ((Nat.lt_two_pow_self).le.trans (Nat.lt_two_pow_self).le)
  exact (Nat.pow_le_pow_right two_pos (ht.trans h1)).trans (Nat.pow_le_pow_left hX _)

private theorem two_le_twice_floor_exp_add_one (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)

private theorem arithmetic_scale_of_bound_le (𝒢 : Germ ℚ) {a X L L' k k' : ℕ} (h : 𝒢.ArithmeticScaleConditions a X L k) (hL : a ≤ L')
    (hle : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) : 𝒢.ArithmeticScaleConditions a X L' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, hL, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (polynomial_size_bounds_mono_2 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (polynomial_size_bounds_mono_2 hle))⟩⟩

private theorem genus_bound_sum_le (a : ℕ) : submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 5 := by
  unfold submodule_dimension_bound_of_span
  set c := 1000 * (a + 1)
  have hc : 4 ≤ c := by omega
  have h2 : 4 ≤ c ^ 2 := hc.trans (Nat.le_self_pow (by norm_num) c)
  have h13 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
  have h23 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : c ^ 5 = c ^ 2 * c ^ 3 := by ring
  rw [e, pow_one]
  nlinarith

private theorem genus_bound_mono_1 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a k' :=
  Nat.pow_le_pow_right (by positivity) h

private theorem equivariant_domain_map_mono_1 (h_loc_1609 : absolute_value_integral_condition) (𝒢 : Germ ℚ) {X L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X)
    (hL : L ≤ L') (h : 𝒢.EquivariantDomainMap X L f) : 𝒢.EquivariantDomainMap X L' f :=
  (h_loc_1609 ℚ 𝒢 0 X L).1 X L' f hX le_rfl hL h

private theorem equivariant_sum_bound (h_loc_1609 : absolute_value_integral_condition) (𝒢 : Germ ℚ) {a X L : ℕ} {ι : Type} [Fintype ι]
    (y : ι → 𝒢.K) (c : ι → ℤ) (hs : 𝒢.s ≤ a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) (hcard : card ι ≤ 2 ^ a)
    (hy : ∀ i, 𝒢.EquivariantDomainMap X L (y i)) (hc : ∑ i, (c i).natAbs ≤ 2 ^ L) :
    𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (∑ i, y i * (c i : 𝒢.K)) := by
  have hS : projective_point_field_condition X (size L) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) := by
    refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
    · refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans
        ((by norm_num : 1 ≤ 2).trans (two_le_twice_floor_exp_add_one L))
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · exact (coefficient_height_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => coefficient_height_const_mul_var i (c i)).trans
        (hc.trans (two_pow_le_pow_size le_rfl hX)))
  have h := (h_loc_1609 ℚ 𝒢 a X L).2.2.2.1 ι y _ hs h_ne_zero_72 hX hcard hy hS
  simpa [mul_comm] using h

private theorem equivariant_product_sum_bound (h_loc_1609 : absolute_value_integral_condition) (𝒢 : Germ ℚ) {a X L : ℕ} {μ : Type} [Fintype μ]
    (y z : μ → 𝒢.K) (c : ℤ) (hs : 𝒢.s ≤ a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) (hcard : 2 * card μ ≤ 2 ^ a)
    (hy : ∀ k, 𝒢.EquivariantDomainMap X L (y k)) (hz : ∀ k, 𝒢.EquivariantDomainMap X L (z k)) (hc : card μ + c.natAbs ≤ 2 ^ L) :
    𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (∑ k, y k * z k + c) := by
  have hS : projective_point_field_condition X (size L) (∑ k, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k) +
      MvPolynomial.C c : MvPolynomial (μ ⊕ μ) ℤ) := by
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans (two_le_twice_floor_exp_add_one L)
      simp
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · refine (coefficient_height_add_le_2 _ _).trans (le_trans ?_ (hc.trans (two_pow_le_pow_size le_rfl hX)))
      refine Nat.add_le_add ((coefficient_height_sum_le _ _).trans ?_) (coefficient_height_nat_cast c)
      refine (Finset.sum_le_sum fun k _ => coefficient_height_mul_variables_le_one _ _).trans ?_
      simp
  have hyz : ∀ i, 𝒢.EquivariantDomainMap X L (Sum.elim y z i) := fun i => by cases i <;> simp [hy, hz]
  have h := (h_loc_1609 ℚ 𝒢 a X L).2.2.2.1 (μ ⊕ μ) (Sum.elim y z) _ hs h_ne_zero_72 hX
    (by simpa [Fintype.card_sum, two_mul] using hcard) hyz hS
  simpa using h

theorem polynomial_prime_independence : prime_linear_relation_of_affine_ratio_cover := by
  intro h_loc_1609 h_loc_3778 h_arg_2837 h_arg_12386 𝒢 a X L j h κ ν _ _ v Ψ h_arg_11099 ha hj h_loc_18598 hΨ hH
  obtain ⟨m, B, h_linIndep_55, h_arg_2178, h_ne_zero_85⟩ := hH
  have ten_101 : card ν ≤ card ν ^ 2 ∧ card ν ^ 2 ≤ card ν ^ 4 := by
    rcases Nat.eq_zero_or_pos (card ν) with h0 | h0
    · simp [h0]
    · exact ⟨Nat.le_self_pow (by norm_num) _, Nat.pow_le_pow_right h0 (by norm_num)⟩
  have hna : card ν ≤ a := by linarith [ten_101.1, ten_101.2]
  have polynomial_differentiation : a < 2 ^ a := Nat.lt_two_pow_self
  have hs : 𝒢.s ≤ a := h_arg_11099.1
  have h_ne_zero_72 : a ≤ L := h_arg_11099.2.1
  have hX : 2 ≤ X := h_arg_11099.2.2.1
  have h_loc_3226 := genus_bound_sum_le a
  have h_le_7490 : 𝒢.ArithmeticScaleConditions a X L 4 :=
    arithmetic_scale_of_bound_le 𝒢 h_arg_11099 h_ne_zero_72 (Nat.add_le_add_left (genus_bound_mono_1 a (by norm_num)) L)
  have h_loc_21996 : 𝒢.ArithmeticScaleConditions a X (L + submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 1) 2 := arithmetic_scale_of_bound_le 𝒢 h_arg_11099 (by omega) (by omega)
  obtain ⟨h_arg_2439, m', ℓ, hlen, h_loc_8870, hli, hlo_136⟩ := h_arg_12386 𝒢 a X L j κ ν v Ψ h_le_7490 hna hj h_loc_18598 hΨ
  have hmm : m' = m := by
    have e1 := finrank_span_eq_card hli
    have e2 := finrank_span_eq_card h_linIndep_55
    rw [hlo_136] at e1
    rw [h_arg_2178] at e2
    simpa using e1.symm.trans e2
  subst hmm
  have hmn : m' ≤ card ν := by simpa using h_linIndep_55.fintype_card_le_finrank
  set R : Matrix (Fin m') ν 𝒢.K := Matrix.of fun i l => iterated_derivation v (ℓ i) (Ψ l) with h_loc_18331
  have h_loc_11311 : ∀ i l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3) (R i l) := fun i l => h_arg_2439 (ℓ i) (hlen i).le l
  have hRA : ∀ i l, R i l ∈ 𝒢.z.A := fun i l => (h_loc_11311 i l).1
  obtain ⟨T, hRT⟩ : ∃ T : Matrix (Fin m') (Fin m') ℚ, R.map 𝒢.z.val = T * B := by
    have hc : ∀ i, ∃ c : Fin m' → ℚ, ∑ k, c k • B.row k = (R.map 𝒢.z.val) i := fun i => by
      rw [← Submodule.mem_span_range_iff_exists_fun, h_arg_2178, ← hlo_136]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose c hc using hc
    refine ⟨Matrix.of c, ?_⟩
    ext i l
    rw [← hc i]
    simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
  have h_ne_zero_108 : T.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, h_loc_6340⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (funext (Fintype.linearIndependent_iff.1 hli c ?_))
    have h1 : c ᵥ* R.map 𝒢.z.val = 0 := by
      rw [hRT, ← Matrix.vecMul_vecMul, h_loc_6340, Matrix.zero_vecMul]
    rw [← h1]
    ext l
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, h_loc_18331]
  obtain ⟨𝒬, h_arg_14213, coordinate_pairing, hw⟩ := h_arg_2837 ν m' B h_linIndep_55
  have h_le_5633 : card ν ≤ 2 ^ a := by omega
  have key : ∀ Q ∈ 𝒬, IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det ∧ ∀ i l,
      ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l ∈ 𝒢.z.A ∧
      𝒢.z.val (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l) = ((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l ∧
      ∀ c : ℤ, c.natAbs ≤ 1 →
        𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 5) (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l + c) := by
    intro Q hQ
    obtain ⟨hQb, h_arg_2447, -⟩ := coordinate_pairing Q hQ
    have hsum : ∀ k, ∑ l, (Q l k).natAbs ≤ 2 ^ (L + submodule_dimension_bound_of_span a 3) := fun k => by
      calc ∑ l, (Q l k).natAbs ≤ ∑ _l : ν, 2 ^ (3 * card ν ^ 2) :=
            Finset.sum_le_sum fun l _ => by
              have h1 := hQb l k
              rw [Int.abs_eq_natAbs] at h1
              exact_mod_cast h1
        _ = card ν * 2 ^ (3 * card ν ^ 2) := by simp
        _ ≤ 2 ^ card ν * 2 ^ (3 * card ν ^ 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (card ν + 3 * card ν ^ 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (L + submodule_dimension_bound_of_span a 3) := Nat.pow_le_pow_right two_pos (by linarith [ten_101.1, ten_101.2])
    have h_loc_386 : ∀ i k, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 1) ((R * Q.map ((↑) : ℤ → 𝒢.K)) i k) :=
      fun i k => by
        have h1 := equivariant_sum_bound h_loc_1609 𝒢 (R i) (fun l => Q l k) hs (by omega) hX h_le_5633
          (fun l => h_loc_11311 i l) (hsum k)
        simpa [Matrix.mul_apply] using h1
    obtain ⟨-, h_loc_8950, h_arg_13768⟩ :=
      (h_loc_3778 ℚ 𝒢 a X _ h_loc_21996).2.1 (Fin m') _ (by simpa using hmn.trans hna) h_loc_386
    have h_mem_252 : ∀ i k, (R * Q.map ((↑) : ℤ → 𝒢.K)) i k ∈ 𝒢.z.A := fun i k => (h_loc_386 i k).1
    have h_loc_14559 : (R * Q.map ((↑) : ℤ → 𝒢.K)).map 𝒢.z.val =
        R.map 𝒢.z.val * Q.map ((↑) : ℤ → ℚ) := by
      rw [map_matrix_mul_3 𝒢.z R (Q.map ((↑) : ℤ → 𝒢.K)) hRA (fun l k => intCast_mem _ _)]
      congr 1
      ext l k
      simp [valuation_algebra_map_pow_1]
    have dif_105 : IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      have h1 := det_mem_and_map_1 𝒢.z _ h_mem_252
      rw [h0, place_val_zero, h_loc_14559, hRT, Matrix.mul_assoc, Matrix.det_mul] at h1
      exact mul_ne_zero h_ne_zero_108 h_arg_2447 h1.symm
    have h_loc_18735 : ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R).map 𝒢.z.val =
        (B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B := by
      rw [map_matrix_mul_3 _ _ _ (fun i k => (h_loc_8950 i k).1) hRA, h_arg_13768, h_loc_14559, hRT,
        Matrix.mul_assoc T B, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 h_ne_zero_108)]
    refine ⟨dif_105, fun i l => ⟨?_, congrFun (congrFun h_loc_18735 i) l, fun c hc => ?_⟩⟩
    · rw [Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (h_loc_8950 i k).1 (hRA k l)
    · have commute_adjoin_of_commute_pow : card (Fin m') + c.natAbs ≤ 2 ^ (L + submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2) := by
        have h1 : card ν + 1 ≤ 2 ^ card ν := Nat.lt_two_pow_self
        have h2 : 2 ^ card ν ≤ 2 ^ (L + submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2) :=
          Nat.pow_le_pow_right two_pos (by omega)
        simp only [Fintype.card_fin]
        omega
      have h1 := equivariant_product_sum_bound h_loc_1609 𝒢 (fun k => (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ i k)
        (fun k => R k l) c hs (by omega) hX
        (by simp only [Fintype.card_fin]; linarith [ten_101.1, ten_101.2]) (fun k => h_loc_8950 i k)
        (fun k => equivariant_domain_map_mono_1 h_loc_1609 𝒢 (by omega) (by omega) (h_loc_11311 k l)) commute_adjoin_of_commute_pow
      rw [Matrix.mul_apply]
      exact equivariant_domain_map_mono_1 h_loc_1609 𝒢 (by omega) (by omega) h1
  let e : 𝒬 × Fin m' × ν → ℚ := fun t => ((B * t.1.1.map ((↑) : ℤ → ℚ))⁻¹ * B) t.2.1 t.2.2
  let c : 𝒬 × Fin m' × ν → ℤ := fun t => if e t = 0 then 1 else 0
  let g : 𝒬 × Fin m' × ν → 𝒢.K :=
    fun t => ((R * t.1.1.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) t.2.1 t.2.2 + c t
  have h_loc_15625 : ∀ t, 𝒢.z.val (g t) = if e t = 0 then 1 else e t := by
    intro t
    obtain ⟨-, h_loc_576⟩ := key t.1.1 t.1.2
    rw [val_add_int _ (h_loc_576 _ _).1, (h_loc_576 _ _).2.1]
    change e t + ((c t : ℤ) : ℚ) = _
    by_cases he : e t = 0 <;> simp [c, he]
  have hc1 : ∀ t, (c t).natAbs ≤ 1 := fun t => by
    simp only [c]
    split_ifs <;> simp
  have h_loc_8800 : 0 ≤ system_height_weight B := logHeight_nonneg _
  refine ⟨card (𝒬 × Fin m' × ν), g ∘ (Fintype.equivFin _).symm, ⟨?_, fun k => ⟨?_, ?_⟩⟩,
    fun k => ?_, fun w => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    have h1 : 𝒬.card * (m' * card ν) ≤ (2 * card ν ^ 2 + 2) * (card ν * card ν) :=
      Nat.mul_le_mul h_arg_14213 (Nat.mul_le_mul_right _ hmn)
    nlinarith [ten_101.1, ten_101.2]
  · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
    exact ((key t.1.1 t.1.2).2 t.2.1 t.2.2).2.2 (c t) (hc1 t)
  · rw [Function.comp_apply, h_loc_15625]
    split_ifs with he
    · exact one_ne_zero
    · exact he
  · rw [Function.comp_apply, h_loc_15625]
    split_ifs with he
    · rw [logHeight₁_one]
      have h5 : (0 : ℝ) ≤ 5 * (card ν : ℝ) ^ 3 := by positivity
      linarith [h_loc_8800.trans h_ne_zero_85]
    · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
      exact ((coordinate_pairing t.1.1 t.1.2).2.2 t.2.1 t.2.2).trans (by linarith)
  · obtain ⟨Q, hQ, h_mem_1677, h_arg_10811⟩ := hw w
    obtain ⟨dif_105, h_loc_576⟩ := key Q hQ
    refine ⟨m', (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R, Q, hmn, fun x hx => ?_, fun i => ?_,
      fun i l => ?_, h_arg_10811⟩
    · rw [← h_loc_8870, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨d, rfl⟩ := hx
      have hd : (∑ i, d i • (iterated_derivation v (ℓ i) ∘ Ψ)) = d ᵥ* R := by
        ext l
        simp [Matrix.vecMul, dotProduct, Finset.sum_apply, h_loc_18331]
      rw [hd, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc R,
        Matrix.mul_nonsing_inv_cancel_left _ _ dif_105]
    · rw [← h_arg_2178, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun k => (B * Q.map ((↑) : ℤ → ℚ))⁻¹ i k, ?_⟩
      ext l
      rw [Function.comp_apply, (h_loc_576 i l).2.1]
      simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
    · refine ⟨Fintype.equivFin _ (⟨Q, hQ⟩, i, l), c (⟨Q, hQ⟩, i, l), by simp [g], ?_⟩
      rw [Function.comp_apply, Equiv.symm_apply_apply, h_loc_15625]
      split_ifs with he
      · cases w <;> simp [rational_place_norm]
      · exact h_mem_1677 i l

end w_arith.V.number_field_polynomial_2
