import P.FiniteSupportFieldCondition_M06217
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Variants_1

open Module
open scoped NNReal Classical

theorem analytic_coordinates_of_denominator_ne_zero (hC : Bou_101) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (E : CartierDivisor k K)
    (hE : 2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels) (P Q : Place_1 k K) :
    ∃ u ∈ galois_double_theta_translate k E, u ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le u = -E P ∧ Q.valuation_pow_degree_le_of_total_degree_le u = -E Q := by
  have ex : ∀ R, ∃ u ∈ galois_double_theta_translate k E, u ∉ galois_double_theta_translate k (E - Finsupp.single R 1) := fun R => SetLike.not_le_iff_exists.mp fun h => by
    have := hC.field_algebra_condition_18 k K (E - Finsupp.single R 1)
    have h1 := Submodule.finrank_mono h
    have h2 := hC.finsupp_condition k K E R hE
    omega
  have sum_109 : ∀ R, ∀ u ∈ galois_double_theta_translate k E, u ∉ galois_double_theta_translate k (E - Finsupp.single R 1) → u ≠ 0 ∧ R.valuation_pow_degree_le_of_total_degree_le u = -E R := fun R u h1 h2 => by
    have u0 : u ≠ 0 := fun h => h2 (h ▸ zero_mem _)
    rw [hC.algebraic_extension_condition_1] at h1 h2
    refine ⟨u0, not_not.mp fun h => h2 fun T => .inr ?_⟩
    have := (h1 T).resolve_left u0
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with e
    · subst e
      omega
    · omega
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := ex P
  obtain ⟨v, v1, v2⟩ := ex Q
  by_cases h1 : u ∈ galois_double_theta_translate k (E - Finsupp.single Q 1)
  swap
  · exact ⟨u, u1, (sum_109 P u u1 mem_subfield_of_algebraic_sequence).1, (sum_109 P u u1 mem_subfield_of_algebraic_sequence).2, (sum_109 Q u u1 h1).2⟩
  by_cases h2 : v ∈ galois_double_theta_translate k (E - Finsupp.single P 1)
  swap
  · exact ⟨v, v1, (sum_109 Q v v1 v2).1, (sum_109 P v v1 h2).2, (sum_109 Q v v1 v2).2⟩
  have h3 := sum_109 P _ (add_mem u1 v1) fun h => mem_subfield_of_algebraic_sequence ((Submodule.add_mem_iff_left _ h2).mp h)
  exact ⟨_, add_mem u1 v1, h3.1, h3.2, (sum_109 Q _ (add_mem u1 v1) fun h => v2 ((Submodule.add_mem_iff_right _ h1).mp h)).2⟩

theorem exists_rank_bound_of_valuation_le (hC : Bou_101) (hK : directional_valuation_condition_2) (rr : intermediate_valuation_condition_4) {L : Type} [Field L] (S : FiniteFieldFamily L) (conn : S.LocalSiegelChart)
    (α : S.monodromy_comparison_condition) (hα : α ∉ S.filtration_data_of_injective_cast) (k : ℤ) (hk : 1 ≤ k) (E₀ : ∀ i, CartierDivisor L (S.K i))
    (h0 : ∀ i P, E₀ i P = if α = ⟨i, P⟩ then k else 0) : 2 * (finrank L (S.FilteredRationalSection 1 E₀) : ℤ) ≤ ∑ i, S.d i + 2 * k := by
  obtain ⟨-, eventually_one_le_weighted_norm_sq, ge, -, -, mem, -⟩ := hK L S
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ Q : ∀ i, Place_1 L (S.K i), (∀ i, ⟨i, Q i⟩ ∉ S.filtration_data_of_injective_cast) ∧ Q α.1 = α.2 := by
    choose Q hQ using fun i => (S.unmarked_fiber_infinite hC.algebraic_field_condition_1 i).nonempty
    refine ⟨Function.update Q α.1 α.2, fun i => ?_, Function.update_self ..⟩
    rcases eq_or_ne i α.1 with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hQ i
  let E : ∀ i, CartierDivisor L (S.K i) := fun i => Finsupp.single (Q i) (if i = α.1 then k else 1)
  have padic_valuation_scale : ∀ β ∈ S.filtration_data_of_injective_cast, β.2 ≠ Q β.1 := fun β hβ h => bracket_quadratic_form_le β.1 (h ▸ hβ)
  have e1 : ∀ β ∈ S.filtration_data_of_injective_cast, E β.1 β.2 = 0 := fun β hβ => Finsupp.single_eq_of_ne (padic_valuation_scale β hβ)
  have e0 : ∀ β ∈ S.filtration_data_of_injective_cast, E₀ β.1 β.2 = 0 := fun β hβ => (h0 _ _).trans (if_neg fun h : α = β => hα (h ▸ hβ))
  have dg : ∀ i, (E i).finrank_adjoin_le_card_of_galois_labels = if i = α.1 then k else 1 := fun i => Finsupp.sum_single_index rfl
  obtain ⟨fin, rk⟩ := rr L S 1 E ∅ e1 (fun _ h => h.elim) (fun _ _ h => h.elim) fun i _ => by
    rw [dg]
    split_ifs <;> omega
  have R : ∀ (D : ∀ i, CartierDivisor L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.component_divisor i + D i) ↔
      ∀ P : Place_1 L (S.K i), P.finrank_le_sum_local_contributions (-(P.valuation_pow_degree_le_of_total_degree_le (S.gen ⟨i, P⟩) + D i P)) f := fun D i f => by
    rw [Frame.R, hC.algebraic_extension_condition_1]
    exact forall_congr' fun P => by rw [(ge ⟨i, P⟩).2]; simp [add_assoc]
  let γ : ∀ i, S.K i := fun i => S.gen ⟨i, Q i⟩ * (Q i).exists_bounded_homogeneous_reduction
  have symmetric_shear_conjugation : ∀ i, γ i ≠ 0 := fun i => mul_ne_zero (ge ⟨i, Q i⟩).1 ((Q i).homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3)
  have g1 : ∀ i, (Q i).valuation_pow_degree_le_of_total_degree_le (γ i) = (Q i).valuation_pow_degree_le_of_total_degree_le (S.gen ⟨i, Q i⟩) + 1 := fun i => by
    rw [hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ (ge ⟨i, Q i⟩).1 ((Q i).homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3), (Q i).rec_101 hC.algebraic_extension_condition_3]
  have reg : ∀ (D : ∀ i, CartierDivisor L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.component_divisor i + D i) →
      (Q i).finrank_le_sum_local_contributions (1 - D i (Q i)) (f * γ i) := fun D i f h => by
    convert (Q i).place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ((R D i f).mp h (Q i)) (.inr (g1 i).ge) using 1
    ring
  have h_loc_9749 : ∀ (j : {i // i ≠ α.1}) f, f ∈ (S.X j).R 1 ((1 : ℤ) • S.component_divisor j + E j) → (Q j).finrank_le_sum_local_contributions 0 (f * γ j) :=
    fun j f h => by simpa [E, j.2] using reg E j f h
  let Φ : S.FilteredRationalSection 1 E →ₗ[L] ({i // i ≠ α.1} → L) :=
    { toFun := fun q j => (Q j).val (q.1 j * γ j)
      map_add' := fun q q' => funext fun j => (congrArg _ (add_mul _ _ _)).trans
        ((Q j).has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (h_loc_9749 j _ (((mem 1 E _ e1).mp q.2).1 j))
          (h_loc_9749 j _ (((mem 1 E _ e1).mp q'.2).1 j)))
      map_smul' := fun c q => funext fun j => (congrArg _ (smul_mul_assoc _ _ _)).trans
        ((Q j).exists_integral_fraction_of_valuation_le_one hC c (h_loc_9749 j _ (((mem 1 E _ e1).mp q.2).1 j))) }
  let e : S.ι → {i // i ≠ α.1} → L := fun i j => if j.1 = i then 1 else 0
  have z : ∀ {i} (P : Place_1 L (S.K i)), P.val (0 : S.K i) = 0 := fun P =>
    (P.place_val_eq_zero_iff hC (.inl rfl)).mpr (.inl rfl)
  have U : ∀ β ∈ S.filtration_data_of_injective_cast, ∃ (u : ∀ i, S.K i) (a : L), (∀ i, u i ∈ (S.X i).R 1 ((1 : ℤ) • S.component_divisor i + E i)) ∧
      (∀ δ ∈ S.filtration_data_of_injective_cast, δ.2.val (u δ.1 * S.gen δ) = if δ = β then 1 else 0) ∧ a ≠ 0 ∧
        ∀ j : {i // i ≠ α.1}, (Q j).val (u j * γ j) = a * e β.1 j := by
    rintro ⟨i, P⟩ hβ
    have ne : P ≠ Q i := padic_valuation_scale _ hβ
    obtain ⟨u, u1, u0, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := analytic_coordinates_of_denominator_ne_zero hC ((S.X i).K + Finsupp.single P 1 + Finsupp.single (Q i) 1) (by
      rw [CartierDivisor.support_partial_degree_add, CartierDivisor.support_partial_degree_add, hC.algebraic_extension_condition_2, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega) P (Q i)
    have u4 := fun T => ((hC.algebraic_extension_condition_1 _ _ _ _).mp u1 T).resolve_left u0
    have coordinate_valuation_data : ∀ T : Place_1 L (S.K i), T.valuation_pow_degree_le_of_total_degree_le (S.gen ⟨i, T⟩) = (S.X i).K T + if ⟨i, T⟩ ∈ S.filtration_data_of_injective_cast then 1 else 0 :=
      fun T => (ge ⟨i, T⟩).2.trans (by rw [eventually_one_le_weighted_norm_sq])
    have h_loc_20641 := fun T : Place_1 L (S.K i) => hC.intermediate_field_polynomial_condition_holds_6 _ _ T _ _ u0 (ge ⟨i, T⟩).1
    simp only [Finsupp.add_apply, Finsupp.single_apply, ne, ne.symm, if_true, if_false] at mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4
    have p0 : P.valuation_pow_degree_le_of_total_degree_le (u * S.gen ⟨i, P⟩) = 0 := by rw [h_loc_20641, coordinate_valuation_data, if_pos hβ]; omega
    have p1 := (P.value_ne_zero_iff_order_eq_zero hC (mul_ne_zero u0 (ge ⟨i, P⟩).1) (.inr p0.ge)).mpr p0
    have tendsto_inv_pow_at_top_zero : (Q i).valuation_pow_degree_le_of_total_degree_le (u * γ i) = 0 := by rw [hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ u0 (symmetric_shear_conjugation i), g1, coordinate_valuation_data, if_neg (bracket_quadratic_form_le i)]; omega
    refine ⟨Pi.single i ((P.val (u * S.gen ⟨i, P⟩))⁻¹ • u), _, fun j => ?_, ?_, mul_ne_zero (inv_ne_zero p1)
      (((Q i).value_ne_zero_iff_order_eq_zero hC (mul_ne_zero u0 (symmetric_shear_conjugation i)) (.inr tendsto_inv_pow_at_top_zero.ge)).mpr tendsto_inv_pow_at_top_zero), ?_⟩
    · rcases eq_or_ne j i with rfl | h
      swap
      · exact Pi.single_eq_of_ne (M := S.K) h _ ▸ zero_mem _
      rw [Pi.single_eq_same]
      refine Submodule.smul_mem _ _ ((R E j u).mpr fun T => .inr (le_trans ?_ (u4 T)))
      have : P = T → (⟨j, T⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast := fun h => h ▸ hβ
      simp only [coordinate_valuation_data, E, Finsupp.single_apply]
      split_ifs <;> first | omega | tauto
    · rintro ⟨j, T⟩ hδ
      rcases eq_or_ne j i with rfl | h
      swap
      · rw [Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg fun e => h (congrArg Sigma.fst e)]
      rw [Pi.single_eq_same, smul_mul_assoc]
      rcases eq_or_ne P T with rfl | h
      · rw [if_pos rfl, P.exists_integral_fraction_of_valuation_le_one hC _ (.inr p0.ge), inv_mul_cancel₀ p1]
      · have t1 := u4 T
        have t2 := h_loc_20641 T
        rw [if_neg h, if_neg (padic_valuation_scale _ hδ).symm] at t1
        rw [coordinate_valuation_data, if_pos hδ] at t2
        rw [if_neg fun e : (⟨j, T⟩ : S.monodromy_comparison_condition) = ⟨j, P⟩ => h (eq_of_heq (Sigma.mk.inj e).2).symm,
          T.exists_integral_fraction_of_valuation_le_one hC _ (.inr (by omega)),
          (T.place_val_eq_zero_iff hC (.inr (by omega))).mpr (.inr (by omega)), mul_zero]
    · rintro ⟨j, hj⟩
      rcases eq_or_ne j i with rfl | h
      · simp only [e, Pi.single_eq_same, if_true, mul_one, smul_mul_assoc]
        exact (Q j).exists_integral_fraction_of_valuation_le_one hC _ (.inr tendsto_inv_pow_at_top_zero.ge)
      · simp only [e, Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg h, mul_zero]
  have all := conn {i | e i ∈ LinearMap.range Φ}
    ⟨α.1, 0, (map_zero Φ).trans (funext fun j => (if_neg j.2).symm)⟩ fun β h => by
      by_cases hβ : β ∈ S.filtration_data_of_injective_cast
      swap
      · rwa [S.not_mem_iff_fixed.mp hβ]
      obtain ⟨u, a, u1, mem_subfield_of_algebraic_sequence, -, triple_sub_one_mul_eq_zero⟩ := U β hβ
      obtain ⟨v, c, v1, v2, c0, v3⟩ := U _ (S.adjoint_mem_iff.mpr hβ)
      have weighted_product_pos_and_bound : ∀ {w : ∀ i, S.K i}, (∀ i, w i ∈ (S.X i).R 1 ((1 : ℤ) • S.component_divisor i + E i)) → ∀ δ ∈ S.filtration_data_of_injective_cast,
          δ.2.finrank_le_sum_local_contributions 0 (w δ.1 * S.gen δ) := fun h δ hδ => by
        simpa [e1 δ hδ] using δ.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ((R E _ _).mp (h δ.1) δ.2) (.inr (le_refl (δ.2.valuation_pow_degree_le_of_total_degree_le (S.gen δ))))
      have abs_sum_le_of_forall_le : ∀ δ ∈ S.filtration_data_of_injective_cast, δ.2.val ((u - v) δ.1 * S.gen δ ^ (1 : ℤ)) =
          (if δ = β then 1 else 0) - if δ = S.adj_100 β then 1 else 0 := fun δ hδ => by
        rw [zpow_one, Pi.sub_apply, sub_mul, δ.2.val_sub_1 hC (weighted_product_pos_and_bound u1 δ hδ) (weighted_product_pos_and_bound v1 δ hδ), mem_subfield_of_algebraic_sequence δ hδ, v2 δ hδ]
      have m : u - v ∈ S.FilteredRationalSection 1 E := (mem 1 E _ e1).mpr ⟨fun i => sub_mem (u1 i) (v1 i), fun δ hδ => by
        rw [abs_sum_le_of_forall_le δ hδ, abs_sum_le_of_forall_le _ (S.adjoint_mem_iff.mpr hδ)]
        simp [S.adjoint_relation_injective_1.eq_iff, S.adjoint_involutive.eq_iff, @eq_comm _ δ (S.adj_100 β)]⟩
      refine ((LinearMap.range Φ).smul_mem_iff (x := e (S.adj_100 β).1) c0).mp ?_
      convert sub_mem (Submodule.smul_mem _ a h) (LinearMap.mem_range_self Φ ⟨_, m⟩) using 1
      funext j
      change c * _ = a * _ - (Q j).val ((u j - v j) * γ j)
      rw [sub_mul, (Q j).val_sub_1 hC (h_loc_9749 j _ (u1 j)) (h_loc_9749 j _ (v1 j)), triple_sub_one_mul_eq_zero, v3, sub_sub_cancel]
  have top : LinearMap.range Φ = ⊤ := eq_top_iff.mpr fun f _ => by
    rw [pi_eq_sum_univ' f]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [show Pi.single j 1 = e j.1 from funext fun i => by simp [e, Subtype.val_inj, Pi.single_apply]]
    exact Set.eq_univ_iff_forall.mp all j.1
  have le : S.FilteredRationalSection 1 E₀ ≤ (LinearMap.ker Φ).map (S.FilteredRationalSection 1 E).subtype := fun q hq => by
    obtain ⟨h1, h2⟩ := (mem 1 E₀ q e0).mp hq
    have m : q ∈ S.FilteredRationalSection 1 E := (mem 1 E q e1).mpr ⟨fun i => (R E i _).mpr fun P =>
      P.place_order_antitone ?_ ((R E₀ i _).mp (h1 i) P), h2⟩
    · refine ⟨⟨q, m⟩, funext fun j => ?_, rfl⟩
      have := reg E₀ j _ (h1 j)
      rw [h0, if_neg fun h => j.2 (congrArg Sigma.fst h).symm, sub_zero] at this
      exact ((Q j).place_val_eq_zero_iff hC ((Q j).place_order_antitone zero_le_one this)).mpr this
    · rw [h0]
      split_ifs with h
      · subst h
        simp [E, show Q i = P from definable_formula_exists_arrays]
      · simp only [E, Finsupp.single_apply]
        split_ifs <;> omega
  have f1 := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  have f2 := Φ.finrank_range_add_finrank_ker
  rw [top, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_subtype] at f2
  simp only [dg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, nsmul_one] at rk
  rw [Finset.card_eq_one.mpr ⟨α.1, by ext; simp⟩, one_smul] at rk
  simp only [ne_eq] at f2
  omega

theorem presentation_finsupp_variant : Bou_101 → GaussSumFactorizationData → DifferentialExactness → intermediate_valuation_condition_4 → presentation_parameter_condition → Variants_1.finsupp_linear_condition := by
  intro hC hK hF rr h_loc_21030 L Ω F _ _ _ _ _ _ t hB hg X b S M hM x hx k hk
  refine ((hF L Ω F t hB hg X b S M hM).2.2.2.2 1 _ fun y hy => ?_).2 ?_
  · rwa [not_not.mp fun h => hy (Finsupp.single_eq_of_ne h)]
  have h1 := exists_rank_bound_of_valuation_le hC hK.skel rr S (h_loc_21030 L Ω F t hB hg X b S M hM) _ hx k hk (M.push (Finsupp.single x k))
    fun i P => (M.push_eq_fiber_sum _ i P).trans (Finsupp.sum_single_index (ite_self _))
  have h2 := hC.chart_compatibility Ω F X ((1 : ℤ) • X.K + Finsupp.single x k)
  rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, hC.algebraic_extension_condition_2, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_single_index rfl] at h2
  rw [hK.degree L Ω F t hB X b S M hM.pre] at h1
  rw [Frame.R]
  omega

end w_arith.IntermediateFieldIndependence_2.Variants_1
