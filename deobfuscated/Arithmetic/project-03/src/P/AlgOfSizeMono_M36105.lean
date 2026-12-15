module
public import P.JacobianSystem_M69832

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 w_arith.AbelianHeights_1 Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

private theorem polynomial_bounded_mono {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : Bounded_1 b P) :
    Bounded_1 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_mv_polynomial_variable_of_one_le {σ : Type} {b : ℕ} (hb : 1 ≤ b) (l : σ) : Bounded_1 b (X l : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X l).le.trans hb, ?_⟩
  simp [support_X, Nat.one_le_two_pow]

private theorem bounded_one_3 {σ : Type} (b : ℕ) : Bounded_1 b (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, support_C]
  simp [Nat.one_le_two_pow]

private theorem bounded_constant_mul {σ : Type} {b b' : ℕ} (N : ℕ) {P : MvPolynomial σ ℤ} (hP : Bounded_1 b P)
    (hb : b ≤ b') (hN : N * 2 ^ b ≤ 2 ^ b') : Bounded_1 b' (C (N : ℤ) * P) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP.1.trans hb), ?_⟩
  calc ∑ a ∈ (C (N : ℤ) * P).support, ((C (N : ℤ) * P).coeff a).natAbs
      = ∑ a ∈ P.support, ((C (N : ℤ) * P).coeff a).natAbs := by
        refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
        · rw [mem_support_iff, coeff_C_mul] at ha
          rw [mem_support_iff]
          exact right_ne_zero_of_mul ha
        · rw [notMem_support_iff.1 ha, Int.natAbs_zero]
    _ = N * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ N * 2 ^ b := Nat.mul_le_mul_left _ hP.2
    _ ≤ 2 ^ b' := hN

private theorem alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {b b' : ℕ} (h : b ≤ b')
    (hx : Alg_102 b y x) : Alg_102 b' y x := by
  obtain ⟨H, hH, h_loc_24104, h_loc_17913⟩ := hx
  exact ⟨H, hH, polynomial_bounded_mono h h_loc_24104, h_loc_17913⟩

private theorem factorial_le_two_pow_square (n : ℕ) : n ! ≤ 2 ^ n ^ 2 :=
  calc n ! ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ n ^ 2 := by rw [← pow_mul, sq]

private theorem algebra_map_coordinate_polynomial_eq_aeval (T : FramedConeData g M) (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk P) = aeval (fun l => derivation_minor_term T (.inl l)) P := by
  rw [T.map_coordinate_eq_period_eval]
  refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (period_specialization_1 g).comp T.ρ)
    (g := (aeval (fun l => derivation_minor_term T (.inl l)) : MvPolynomial _ ℤ →ₐ[ℤ] period_scalar_algebra g).toRingHom)
    (fun n => ?_) (fun l => ?_)) P
  · simp
  · show period_specialization_1 g (T.ρ (X l)) = aeval (fun l => derivation_minor_term T (.inl l)) (X l)
    rw [aeval_X]
    rfl

theorem smooth_homogeneous_family_bound_1 {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {s : ℕ} (T : FramedConeData g M)
    (hs : FramedConeSizeBound T s) {N : ℕ} (hN : 0 < N) (h_mem_1729 : N ∣ (G s)!)
    {F : ProjectiveChartData T.cone.generated_field_subalgebra (period_scalar_algebra g) g} (hF : T.SmoothHomogeneousFamily N F)
    (h_loc_18213 : ∀ a, ∃ c, F.coord a = period_scalar_of_rank_data_1 M c) (hcard : card F.index_type ≤ s) (i : F.Open)
    (c : F.index_type) :
    ∃ (τ : Type) (_ : Fintype τ) (y : τ → period_scalar_algebra g) (hy : AlgebraicIndependent ℚ y) (ι : Type) (_ : Fintype ι)
      (w : ι → period_scalar_algebra g) (π : MvPolynomial ι ℤ →+* exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)) F.coord c),
      (FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy).Inv_100 (G (2 * G s ^ 2)) w ∧ Function.Surjective π ∧
      RingHom.ker π = witt_constraint_polynomials w ∧
      ∀ a, ∃ l, (π (X l) : period_scalar_algebra g) = F.coord a / F.coord c ∧ w l ≠ 0 := by
  classical
  obtain ⟨τ, _, y, hy, hτ, h_loc_3638, hsize⟩ := hs.sized
  have h_loc_12541 := hT.1.1.2.1
  have hsG : s < G s := (Nat.lt_pow_self (by omega : 1 < s + 2)).trans_le (hG.2 s) |>.trans_le' (by omega)
  have h_le_7436 : G s ≤ G s ^ 2 := Nat.le_self_pow two_ne_zero _
  have qua_113 : s ≤ 2 * G s ^ 2 := by omega
  have hb1 : 1 ≤ 2 * G s ^ 2 := by omega
  have hbG : 2 * G s ^ 2 ≤ G (2 * G s ^ 2) :=
    ((Nat.lt_pow_self (by omega : 1 < 2 * G s ^ 2 + 2)).trans_le (hG.2 _)).le.trans' (by omega)
  have hN' : N * 2 ^ s ≤ 2 ^ (2 * G s ^ 2) :=
    calc N * 2 ^ s ≤ 2 ^ G s ^ 2 * 2 ^ s :=
          Nat.mul_le_mul_right _ ((Nat.le_of_dvd (Nat.factorial_pos _) h_mem_1729).trans (factorial_le_two_pow_square _))
      _ = 2 ^ (G s ^ 2 + s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * G s ^ 2) := Nat.pow_le_pow_right two_pos (by omega)
  let E : FinitelyIndexedField := FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy
  let u : T.cone.θ ⊕ T.cone.η → period_scalar_algebra g := fun l => derivation_minor_term T (.inl l)
  let A := localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)
  let w : (T.cone.θ ⊕ T.cone.η) ⊕ Option F.index_type → period_scalar_algebra g :=
    Sum.elim u fun o => o.elim (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (F.den i))⁻¹
      fun a => F.coord a / F.coord c
  have hu : ∀ l, Alg_102 (2 * G s ^ 2) y (u l) := fun l => alg_of_size_mono qua_113 (hsize (.inl l))
  have hfc : ∀ a, Alg_102 (2 * G s ^ 2) y (period_scalar_of_rank_data_1 M a) := fun a =>
    alg_of_size_mono qua_113 (hsize (.inr a))
  have hden : algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (F.den i) ≠ 0 :=
    (map_ne_zero_iff _ T.polynomial_algebra_map_injective).2 (hF.den_eq i ▸ T.denominator_ne_zero_1 hN _)
  have h_loc_23722 : Alg_102 (G (2 * G s ^ 2)) y (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (F.den i))⁻¹ := by
    refine (h_loc_12541 E (2 * G s ^ 2) _).1 u _ hu ?_
    refine ⟨1, C (N : ℤ) * T.ch (hF.index_equiv_1 i), bounded_one_3 _,
      bounded_constant_mul N (hs.filtered_piece_le_homogeneous_image.2.2.1 _) qua_113 hN', ?_, ?_⟩
    · rw [← algebra_map_coordinate_polynomial_eq_aeval, ← FramedConeData.exists_denominator_of_polynomial_relation, ← hF.den_eq]
      exact hden
    · rw [← algebra_map_coordinate_polynomial_eq_aeval, ← FramedConeData.exists_denominator_of_polynomial_relation, ← hF.den_eq, map_one]
      exact mul_inv_cancel₀ hden
  have h_loc_23843 : ∀ a, Alg_102 (G (2 * G s ^ 2)) y (F.coord a / F.coord c) := fun a => by
    obtain ⟨coeff_add_2, hca⟩ := h_loc_18213 a
    obtain ⟨cc, hcc⟩ := h_loc_18213 c
    refine (h_loc_12541 E (2 * G s ^ 2) _).1 (period_scalar_of_rank_data_1 M) _ hfc ?_
    refine ⟨X coeff_add_2, X cc, bounded_mv_polynomial_variable_of_one_le hb1 _, bounded_mv_polynomial_variable_of_one_le hb1 _, ?_, ?_⟩
    · rw [aeval_X, ← hcc]
      exact F.selected_coordinate_ne_zero_of_minor_ne_zero c
    · rw [aeval_X, aeval_X, ← hca, ← hcc]
      exact mul_div_cancel₀ _ (F.selected_coordinate_ne_zero_of_minor_ne_zero c)
  have hR : ∀ r : T.cone.generated_field_subalgebra, algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) r ∈ exists_chart_for_parameter_fiber A F.coord c := fun r =>
    (exists_chart_for_parameter_fiber A F.coord c).algebraMap_mem (algebraMap T.cone.generated_field_subalgebra A r)
  have hinv : (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (F.den i))⁻¹ ∈ exists_chart_for_parameter_fiber A F.coord c :=
    (exists_chart_for_parameter_fiber A F.coord c).algebraMap_mem (⟨_, Algebra.subset_adjoin rfl⟩ : A)
  have hw : ∀ l, w l ∈ exists_chart_for_parameter_fiber A F.coord c := by
    rintro (l | _ | a)
    · exact hR (T.cone.coordinate_ring_quotient_mk (X l))
    · exact hinv
    · exact Algebra.subset_adjoin ⟨a, rfl⟩
  have hmem : ∀ p : MvPolynomial _ ℤ, aeval w p ∈ exists_chart_for_parameter_fiber A F.coord c := fun p => by
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p l hp => simpa using mul_mem hp (hw l)
  have h_loc_19073 : ∀ r : T.cone.generated_field_subalgebra, algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) r ∈
      (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] period_scalar_algebra g).range := fun r => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.mem_range _).2 ⟨rename Sum.inl P, by rw [aeval_rename]; exact (algebra_map_coordinate_polynomial_eq_aeval T P).symm⟩
  have hA : ∀ x : A, (x : period_scalar_algebra g) ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] period_scalar_algebra g).range := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr none), by rw [aeval_X]; exact hx.symm⟩
    | algebraMap r => exact h_loc_19073 r
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  have hsurj : ∀ x ∈ exists_chart_for_parameter_fiber A F.coord c, x ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] period_scalar_algebra g).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr (some a)), by rw [aeval_X]; rfl⟩
    | algebraMap a => exact hA a
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  refine ⟨τ, inferInstance, y, hy, _, inferInstance, w,
    (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] period_scalar_algebra g).toRingHom.codRestrict (exists_chart_for_parameter_fiber A F.coord c) hmem,
    ⟨hτ.trans (hsG.le.trans (hG.1 qua_113)), ?_, ?_⟩, ?_, ?_, fun a => ⟨.inr (some a), ?_, ?_⟩⟩
  · have h_le_37 : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
      refine le_trans ?_ h_loc_3638
      rw [card_sum (α := T.cone.θ ⊕ T.cone.η)]
      exact Nat.le_add_right _ _
    rw [card_sum, card_option]
    omega
  · rintro (l | _ | a)
    · exact alg_of_size_mono (hsG.le.trans (hG.1 qua_113)) (hsize (.inl l))
    · exact h_loc_23722
    · exact h_loc_23843 a
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hsurj x hx
    exact ⟨p, Subtype.ext hp⟩
  · ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, ← Subtype.coe_inj]
    rfl
  · show aeval w (X _) = _
    rw [aeval_X]
    rfl
  · exact div_ne_zero (F.selected_coordinate_ne_zero_of_minor_ne_zero a) (F.selected_coordinate_ne_zero_of_minor_ne_zero c)

end w_arith.AbelianHeights_1.PolynomialRelations_11
