import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem mem_span_iff_of_closed {M : Type} [AddCommGroup M] [Module k M] (s : Set M)
    (h0 : (0 : M) ∈ s) (log_height_add_le_of_finrank_le : ∀ a b, a ∈ s → b ∈ s → a + b ∈ s)
    (aeval_smul_of_homogeneous_2 : ∀ (c : k) a, a ∈ s → c • a ∈ s) (x : M) : x ∈ Submodule.span k s ↔ x ∈ s := by
  let p : Submodule k M :=
    { carrier := s
      add_mem' := fun ha hb => log_height_add_le_of_finrank_le _ _ ha hb
      zero_mem' := h0
      smul_mem' := fun c _ hx => aeval_smul_of_homogeneous_2 c _ hx }
  exact ⟨fun hx => (Submodule.span_le (p := p)).mpr subset_rfl hx,
    fun hx => Submodule.subset_span hx⟩

private theorem mem_restricted_product_iff (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (α : Place_1 k F → F) :
    α ∈ place_function_submodule k F ↔ {P : Place_1 k F | ¬ P.finrank_le_sum_local_contributions 0 (α P)}.Finite := by
  unfold place_function_submodule
  refine mem_span_iff_of_closed _ ?_ ?_ ?_ α
  · exact Set.finite_empty.subset fun P hP => hP (P.local_contribution_bound_zero 0)
  · intro a b ha hb
    refine (Set.Finite.union ha hb).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.add_apply] at hP ⊢
    by_contra h
    push Not at h
    exact hP (hA k F P 0 _ _ h.1 h.2)
  · intro c a ha
    refine Set.Finite.subset ha fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Algebra.smul_def] at hP ⊢
    intro h
    exact hP (by simpa using P.place_bound_const_mul hM (P.constant_regular_at_place hC c) h)

private theorem mem_divisor_section_space_iff (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (E : CartierDivisor k F)
    (α : Place_1 k F → F) : α ∈ divisor_section_space E ↔ ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(E P)) (α P) := by
  unfold divisor_section_space
  refine mem_span_iff_of_closed _ ?_ ?_ ?_ α
  · simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    exact fun P => P.local_contribution_bound_zero _
  · intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact fun P => hA k F P _ _ _ (ha P) (hb P)
  · intro c a ha
    simp only [Set.mem_ofPred_eq, Algebra.smul_def] at ha ⊢
    exact fun P => by simpa using P.place_bound_const_mul hM (P.constant_regular_at_place hC c) (ha P)

private theorem mem_place_submodule_of_order_bounds (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (D : CartierDivisor k F)
    {α : Place_1 k F → F} (h : ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(D P)) (α P)) : α ∈ place_function_submodule k F := by
  rw [mem_restricted_product_iff hM hA hC]
  refine D.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hD
  exact hP (by simpa [hD] using h P)

private theorem mul_mem_place_submodule (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (D : CartierDivisor k F)
    {q : F} (hq : ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(D P)) q) {α : Place_1 k F → F} (hα : α ∈ place_function_submodule k F) :
    (fun P => q * α P) ∈ place_function_submodule k F := by
  rw [mem_restricted_product_iff hM hA hC] at hα ⊢
  refine (Set.Finite.union hα D.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
  by_contra h
  push Not at h
  exact hP (by simpa [h.2] using P.place_bound_const_mul hM (hq P) h.1)

private theorem val_100 (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) : P.val (1 : F) = 1 := by
  have h : ∃ c : k, P.finrank_le_sum_local_contributions 1 (1 - algebraMap k F c) := ⟨1, Or.inl (by simp)⟩
  unfold Place_1.val
  split_ifs
  have hc := Classical.choose_spec h
  generalize Classical.choose h = c at hc ⊢
  rw [← map_one (algebraMap k F), ← map_sub] at hc
  exact (sub_eq_zero.mp (P.constant_eq_zero_of_vanishing hC hc)).symm

private theorem differential_ne_zero_of_transcendental (hK : interpolation_polynomial_descent_condition) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (Φ : Frame k F)
    (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : Φ.D z ≠ 0 := by
  intro hDz
  have hx : Φ.x ≠ 0 := by
    intro h
    have h1 := Φ.hD
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have h_loc_8439 : z ≠ 0 := by
    intro h
    rw [h, P.valuation_eq_exp_neg_order] at hz
    exact absurd hz (by norm_num)
  obtain ⟨N, hN2, h_le_3333⟩ : ∃ N : ℕ, 2 ≤ N ∧ 2 ≤ (N : ℤ) + P.valuation_pow_degree_le_of_total_degree_le Φ.x :=
    ⟨(2 - P.valuation_pow_degree_le_of_total_degree_le Φ.x).toNat + 2, by omega, by omega⟩
  have exists_norm_reduction : 2 ≤ P.valuation_pow_degree_le_of_total_degree_le (z ^ N * Φ.x) := by
    rw [hM k F P _ _ (pow_ne_zero _ h_loc_8439) hx, P.valuation_exponent_pow hM h_loc_8439, hz]
    omega
  have h_ne_zero_1084 : z + z ^ N * Φ.x ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, P.valuation_neg hM] at hz
    omega
  have hzw : P.valuation_pow_degree_le_of_total_degree_le (z + z ^ N * Φ.x) = 1 := by
    have h1 : P.finrank_le_sum_local_contributions 1 (z + z ^ N * Φ.x) :=
      hA k F P 1 _ _ (Or.inr hz.ge) (Or.inr (by omega))
    have h_loc_21736 := (P.filtration_iff_le_valuation h_ne_zero_1084).mp h1
    by_contra eva_108
    have h2 : P.finrank_le_sum_local_contributions 2 (z + z ^ N * Φ.x - z ^ N * Φ.x) :=
      P.local_bound_sub hM hA (Or.inr (by omega)) (Or.inr exists_norm_reduction)
    rw [add_sub_cancel_right, P.filtration_iff_le_valuation h_loc_8439] at h2
    omega
  have hD : Φ.D (z + z ^ N * Φ.x) = z ^ N := by
    rw [map_add, hDz, zero_add, Derivation.leibniz, Derivation.leibniz_pow, hDz, Φ.hD]
    simp
  have e1 := hK k F Φ P z hz
  have e2 := hK k F Φ P _ hzw
  rw [hDz, P.valuation_eq_exp_neg_order] at e1
  rw [hD, P.valuation_exponent_pow hM h_loc_8439, hz] at e2
  omega

private theorem nonempty_place_of_extension (hI : intermediate_field_polynomial_property) (h_le_8086 : polynomial_extension_condition_10) : Nonempty (Place_1 k F) := by
  by_contra eva_108
  rw [not_nonempty_iff] at eva_108
  have htop : galois_double_theta_translate k (0 : CartierDivisor k F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [hI k F]
    intro P
    exact eva_108.elim P
  have hfin : FiniteDimensional k (⊤ : Submodule k F) := htop ▸ h_le_8086 k F 0
  have : FiniteDimensional k F := Module.Finite.equiv Submodule.topEquiv
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := k) (F := F)
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

private theorem frame_divisor_estimate (h_loc_14607 : dedekind_arithmetic_condition) (h_le_1916 : divisor_riemann_roch_formula) (h_loc_13004 : valuation_subfield_condition_1) (hI : intermediate_field_polynomial_property)
    (h_le_8086 : polynomial_extension_condition_10) (hRS : polynomial_extension_condition_7) (hK : interpolation_polynomial_descent_condition) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hP : polynomial_extension_condition_13) (Φ : Frame k F) (E : CartierDivisor k F) :
    divisor_degree k E = Module.finrank k (galois_double_theta_translate k (Φ.K - E)) := by
  obtain ⟨γ, hγ⟩ := h_le_1916 k F
  have : FiniteDimensional k (divisor_section_space_1 k E) := (hγ E).1
  have : FiniteDimensional k (galois_double_theta_translate k (Φ.K - E)) := h_le_8086 k F _
  obtain ⟨lam, homogeneous_pred, hdiag⟩ := h_loc_13004 k F Φ
  have hL : ∀ q : F, q ∈ galois_double_theta_translate k (Φ.K - E) → ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-((Φ.K - E) P)) q :=
    fun q hq => (hI k F _ q).mp hq
  have h_loc_1907 : ∀ q : F, q ∈ galois_double_theta_translate k (Φ.K - E) → ∀ a : Place_1 k F → F, ∀ P : Place_1 k F,
      P.finrank_le_sum_local_contributions (-(E P)) (a P) → P.finrank_le_sum_local_contributions (-(Φ.K P)) (q * a P) := by
    intro q hq a P ha
    have h := P.place_bound_const_mul hM (hL q hq P) ha
    rwa [Finsupp.sub_apply, show -(Φ.K P - E P) + -(E P) = -(Φ.K P) by ring] at h
  let C : galois_double_theta_translate k (Φ.K - E) →ₗ[k] place_function_submodule k F →ₗ[k] k :=
    LinearMap.mk₂ k (fun q α => lam (fun P => (q : F) * (α : Place_1 k F → F) P))
      (fun q₁ q₂ α => by rw [← map_add]; congr 1; ext P; simp [add_mul])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_assoc])
      (fun q α₁ α₂ => by rw [← map_add]; congr 1; ext P; simp [mul_add])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_left_comm])
  have h_loc_20775 : ∀ q α, C q α = lam (fun P => (q : F) * (α : Place_1 k F → F) P) := fun _ _ => rfl
  have exists_det_difference_representation : Submodule.comap (place_function_submodule k F).subtype (divisor_section_space E ⊔ exists_rational_shift_diagonal k F) ≤ LinearMap.ker C.flip := by
    intro α hα
    rw [LinearMap.mem_ker]
    ext q
    rw [LinearMap.flip_apply, h_loc_20775, LinearMap.zero_apply]
    rw [Submodule.mem_comap, Submodule.mem_sup] at hα
    obtain ⟨y, hy, d, hd, h_loc_14963⟩ := hα
    have hsplit : (fun P => (q : F) * (α : Place_1 k F → F) P) =
        (fun P => (q : F) * y P) + (fun P => (q : F) * d P) := by
      rw [Submodule.subtype_apply] at h_loc_14963
      ext P
      rw [← h_loc_14963]
      simp [mul_add]
    rw [hsplit, map_add]
    have hy' := (mem_divisor_section_space_iff hM hA hC E y).mp hy
    have h1 : lam (fun P => (q : F) * y P) = 0 := by
      rw [homogeneous_pred _ (mem_place_submodule_of_order_bounds hM hA hC Φ.K fun P => h_loc_1907 q q.2 y P (hy' P)) ∅
        (fun P _ => h_loc_1907 q q.2 y P (hy' P)), Finset.sum_empty]
    have h2 : lam (fun P => (q : F) * d P) = 0 := by
      apply hdiag
      obtain ⟨f, rfl⟩ := hd
      exact ⟨(q : F) * f, by ext P; simp⟩
    rw [h1, h2, add_zero]
  have h_loc_19213 : LinearMap.ker C.flip ≤ Submodule.comap (place_function_submodule k F).subtype (divisor_section_space E ⊔ exists_rational_shift_diagonal k F) := by
    intro α hα
    rw [LinearMap.mem_ker] at hα
    have hα0 : ∀ q : galois_double_theta_translate k (Φ.K - E), lam (fun P => (q : F) * (α : Place_1 k F → F) P) = 0 :=
      fun q => by rw [← h_loc_20775, ← LinearMap.flip_apply, hα, LinearMap.zero_apply]
    set a : Place_1 k F → F := (α : Place_1 k F → F) with h_arg_1638
    have ha : a ∈ place_function_submodule k F := α.2
    have hT : {P : Place_1 k F | ¬ P.finrank_le_sum_local_contributions (-(E P)) (a P)}.Finite := by
      refine (Set.Finite.union ((mem_restricted_product_iff hM hA hC a).mp ha) E.support.finite_toSet).subset
        fun P hP => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
      by_contra h
      push Not at h
      exact hP (by simpa [h.2] using h.1)
    have hout : ∀ P ∉ hT.toFinset, P.finrank_le_sum_local_contributions (-(E P)) (a P) := by
      intro P hP
      by_contra h
      exact hP ((Set.Finite.mem_toFinset hT).mpr h)
    have hRE : Φ.R 1 (-E) = galois_double_theta_translate k (Φ.K - E) := by
      unfold Frame.R
      rw [one_smul, sub_eq_add_neg]
    obtain ⟨f, bracket_cartan_lowering, h_arg_13261⟩ := (h_loc_14607 k F Φ E hT.toFinset a).mpr (by
      intro q hq
      rw [hRE] at hq
      have h := homogeneous_pred _ (mul_mem_place_submodule hM hA hC _ (hL q hq) ha) hT.toFinset
        (fun P hP => h_loc_1907 q hq a P (hout P hP))
      rw [hα0 ⟨q, hq⟩] at h
      rw [h]
      exact Finset.sum_congr rfl fun P _ => by rw [mul_comm])
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup]
    refine ⟨a - fun _ => f, (mem_divisor_section_space_iff hM hA hC E _).mpr fun P => ?_, fun _ => f, ⟨f, rfl⟩,
      sub_add_cancel _ _⟩
    rw [Pi.sub_apply]
    by_cases hP : P ∈ hT.toFinset
    · have h := P.local_bound_neg hM (bracket_cartan_lowering P hP)
      rwa [neg_sub] at h
    · exact P.local_bound_sub hM hA (hout P hP) (h_arg_13261 P hP)
  let Ψ := (Submodule.comap (place_function_submodule k F).subtype (divisor_section_space E ⊔ exists_rational_shift_diagonal k F)).liftQ C.flip exists_det_difference_representation
  have h_loc_17241 : ∀ α q, Ψ (Submodule.Quotient.mk α) q = C q α := fun _ _ => rfl
  have hΨ : Function.Injective Ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ h_loc_19213)
  have hB : Function.Injective Ψ.flip := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra tan_101
    have h_ne_zero_449 : (q : F) ≠ 0 := fun h => tan_101 (Subtype.ext h)
    obtain ⟨P⟩ := nonempty_place_of_extension (k := k) (F := F) hI h_le_8086
    have hz := P.rec_101 hP
    have h_loc_8439 : P.exists_bounded_homogeneous_reduction ≠ 0 := P.homogeneous_reduction_ne_zero hP
    have hDz := differential_ne_zero_of_transcendental hK hM hA Φ P hz
    let α₀ : Place_1 k F → F := fun Q => if Q = P then Φ.D P.exists_bounded_homogeneous_reduction / (P.exists_bounded_homogeneous_reduction * q) else 0
    have hα₀ : α₀ ∈ place_function_submodule k F := by
      rw [mem_restricted_product_iff hM hA hC]
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      by_contra eva_108
      have hne' : Q ≠ P := Set.mem_singleton_iff.not.mp eva_108
      simp only [Set.mem_ofPred_eq, α₀, hne', ↓reduceIte] at hQ
      exact hQ (Q.local_contribution_bound_zero 0)
    have com_102 := LinearMap.congr_fun hq (Submodule.Quotient.mk ⟨α₀, hα₀⟩)
    rw [LinearMap.flip_apply, h_loc_17241, h_loc_20775, LinearMap.zero_apply] at com_102
    have hsum := homogeneous_pred _ (mul_mem_place_submodule hM hA hC _ (hL q q.2) hα₀) {P} (fun Q hQ => by
      rw [Finset.mem_singleton] at hQ
      simp only [α₀, hQ, ↓reduceIte, mul_zero]
      exact Q.local_contribution_bound_zero _)
    rw [Finset.sum_singleton] at hsum
    have hqa : (q : F) * α₀ P = Φ.D P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction := by
      simp only [α₀, ↓reduceIte]
      field_simp
    have has_independent_restrictions : P.finrank_le_sum_local_contributions (-(Φ.K P) - 1) (Φ.D P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction) := by
      right
      rw [P.ord_div hM hDz h_loc_8439, hz, hK k F Φ P _ hz]
      omega
    have bounded_field_representation_one : Φ.D P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction * P.exists_bounded_homogeneous_reduction / Φ.D P.exists_bounded_homogeneous_reduction = 1 := by
      field_simp
    rw [hqa, hRS k F Φ P _ _ hz has_independent_restrictions, bounded_field_representation_one, val_100 hC P] at hsum
    exact one_ne_zero (hsum.symm.trans com_102)
  have h1 := LinearMap.finrank_le_finrank_of_injective hΨ
  have h2 := LinearMap.finrank_le_finrank_of_injective hB
  have e1 : Module.finrank k (galois_double_theta_translate k (Φ.K - E) →ₗ[k] k) = Module.finrank k (galois_double_theta_translate k (Φ.K - E)) :=
    Subspace.dual_finrank_eq
  have e2 : Module.finrank k (divisor_section_space_1 k E →ₗ[k] k) = Module.finrank k (divisor_section_space_1 k E) :=
    Subspace.dual_finrank_eq
  unfold divisor_degree
  exact le_antisymm (h1.trans e1.le) (h2.trans e2.le)

theorem place_submodule_criterion : place_extension_condition := by
  intro h_loc_14607 h_le_1916 h_loc_13004 hI h_le_8086 h_arg_4411 h_arg_6302 hRS hK h_arg_1476 hM hA hC h_arg_12992 hP k F _ _ _ _ Φ E
  exact frame_divisor_estimate h_loc_14607 h_le_1916 h_loc_13004 hI h_le_8086 hRS hK hM hA hC hP Φ E

end w_arith.IntermediateFieldIndependence_2
