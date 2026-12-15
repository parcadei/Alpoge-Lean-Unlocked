import P.DistLeOfRareResidueError_M22062

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valued_number_field_extension_property
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {y y' : T.X} {p : ℕ}

theorem coeff_eq_zero_of_power_relation_1 {F κ : Type} [Field F] [Field κ] (φ : F →+* κ) (q : p.Prime) [CharP κ p] {y : κ} (a : y ^ p ∈ φ.range) (n : y ∉ φ.range)
    (c : Fin p → F) (e : ∑ i, φ (c i) * y ^ i.1 = 0) (i : Fin p) : c i = 0 := by
  let _ := φ.toAlgebra
  have := Fact.mk q
  obtain ⟨b, a⟩ := a
  have d := minpoly.eq_of_irreducible_of_monic (x := y) (X_pow_sub_C_irreducible_of_prime q (a := b) fun z o => n ⟨z, frobenius_inj κ p
    ((map_pow φ z p).symm.trans ((congrArg φ o).trans a))⟩) (by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]; exact a.symm) (Polynomial.monic_X_pow_sub_C b q.ne_zero)
  have l := linearIndependent_pow (K := F) y
  rw [← d, Polynomial.natDegree_X_pow_sub_C] at l
  exact Fintype.linearIndependent_iff.1 l c e i
theorem exists_weighted_relation_lift (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (G : PairedRepresentationBounds m V p) (h : m.WittCoordinateLift V y) (h' : m.WittCoordinateLift V y') (e : ∀ a ∈ m.A V ⊤, V.valuation (T.ev y a - T.ev y' a) < 1) :
    ∃ I τ τ', valuation_relation_condition m V y I τ ∧ valuation_relation_condition m V y' I τ' ∧ ∀ a ∈ m.A V ⊤, WeightedIrreducibilityBounds V (τ a - τ' a) := by
  obtain ⟨I, τ, matrix_reduction_of_auxiliary_bounds⟩ := (weighted_polynomial_degree T m V p G y).1 h
  obtain ⟨c, d, u⟩ := matrix_reduction_of_auxiliary_bounds.2.1
  have u' := (V.valuation.map_eq_of_sub_lt (((Valuation.map_sub_swap _ _ _).trans_lt (e _ (transfer_derivation_mem G c I))).trans_eq u.symm)).trans u
  obtain ⟨Θ, t⟩ := exists_rational_intertwiner_of_weight_vanishing T m V p G c d I (eva_108 u).2
  obtain ⟨τ', k, k'⟩ := t.ev y' (eva_108 u').1
  have h_loc_23332 : valuation_relation_condition m V y' I τ' := ⟨h', ⟨c, d, u'⟩, k⟩
  refine ⟨I, τ, τ', matrix_reduction_of_auxiliary_bounds, h_loc_23332, fun a q μ => ?_⟩
  obtain ⟨N, g, r, s⟩ := t.reg a μ
  have := V.valuation.map_sub_lt (e g (s q)) (valuation_mul_lt_one_of_le_of_lt_1 (e _ (pow_mem (transfer_derivation_mem G c I) N)) (((weighted_polynomial_degree T m V p G y').2 I τ' h_loc_23332 ⟨a, q⟩).1 μ))
  rwa [← eval_mul_transformed_coeff G d (eva_108 u).1 t matrix_reduction_of_auxiliary_bounds.2.2 a μ _ g r, ← k' a μ _ g r, sub_mul, sub_sub_sub_cancel_right, ← mul_sub, map_mul, map_pow, map_pow,
    u, one_pow, one_mul, ← map_sub] at this
theorem exists_common_reduction_denominator {κ ι : Type} [Field κ] [Fintype ι] {r : m.A V ⊤ →+* κ} (h : ReductionCompatible r) (b : ι → κ) :
    ∃ d, r d ≠ 0 ∧ ∀ i, ∃ a, b i * r d = r a := by
  choose a d z e using fun i => exists_valuation_extension_adjoin h (b i)
  exact ⟨∏ i, d i, (map_prod r _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => z i), fun i =>
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)).elim fun c q => ⟨a i * c, by rw [q, map_mul, ← mul_assoc, e, map_mul]⟩⟩
theorem cont_diff_at_sum_smul {σ ι : Type} {s : Finset ι} {F : ι → MvPowerSeries σ ℂ} (h : ∀ i ∈ s, WeightedIrreducibilityBounds V (F i)) : WeightedIrreducibilityBounds V (∑ i ∈ s, F i) := fun μ => by
  rw [map_sum]; exact V.valuation.map_sum_lt one_ne_zero fun i q => h i q μ

theorem det_scaled_evaluations_eq_smul (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (exists_unique_adic_variable_lift : differential_height_valuation_condition) (gp : intermediate_field_valuation_condition_10) (cn : cocharacter_continuation_condition) : filtration_degree_additivity := by
  intro T m _ V p κ _ _ _ r _ G _ R _ cp s g Φ φ A y y' pf reindex_sigma_of_admissible l e galois_valuation_estimate r1 _ cg h1 h2
  have norm_bound_operator_action := m.top_bound_le_subgroup_bound (V := V) l.2.1
  have l' : m.Ari_100 A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨I, τ, τ', c1, c2, u⟩ := exists_weighted_relation_lift weighted_polynomial_degree G cg.1 cg.2.1 fun a q => cg.2.2 a (norm_bound_operator_action q)
  obtain ⟨e1, e2⟩ := exists_unique_adic_variable_lift T m V p G A l.1 l.2.1 e
  have m1 := separates_of_inseparable_comparison pf c1 h1
  have dot_product_singleton_words := separates_of_inseparable_comparison pf c2 h2
  have ist_101 := (weighted_polynomial_degree T m V p G y).2 I τ c1
  have h_mem_1951 : ∀ {y τ}, valuation_relation_condition m V y I τ → m.WittCoordinateLift V (s • g • y) → ∀ f ∈ m.B V A, CompatibleRingLift V (τ (Φ f)) := fun {y τ} c h f q =>
    ((weighted_polynomial_degree T m V p G _).1 h).elim fun I' ⟨τ', c'⟩ => (value_direct_sum_ge_log_card G pf.pb c.2.2.1 c' (fun j => (separates_of_inseparable_comparison pf c h (projective_filtration_family m V j)).1) f).1 (e1 _ _ _ c' f q)
  have h_loc_23199 : ∀ f ∈ m.B V A, WeightedIrreducibilityBounds V (τ f - τ' f) := fun f q => by
    let a := fun y τ (c : valuation_relation_condition m V y I τ) => ((τ : T.R →+* ZeroFreePolydisc T ℂ).comp (m.B V A).subtype).codRestrict (complex_power_series_subring V _)
      fun f => compatible_lift_iff_mem_range.1 (e1 y I τ c f.1 f.2)
    have k : ∀ F : complex_power_series_subring V (Fin (T.n + 1)), IsUnit (reduce_power_series V F) ↔ ¬ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [residue_series_map, isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact ((residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).not
    have := e2 _ (maximalIdeal _) ((reduce_power_series V).comp (a y τ c1)) ((reduce_power_series V).comp (a y' τ' c2)) (maximalIdeal.isMaximal _).ne_top
      (fun f q => sub_eq_zero.1 ((map_sub (reduce_power_series V) (a y τ c1 f) (a y' τ' c2 f)).symm.trans
        ((smod_iff_pow_dvd_sub (a y τ c1 f - a y' τ' c2 f)).1 (u f.1 q)))) (cg.1.2.imp fun c o => ⟨o.1, fun f z =>
        (k (a y τ c1 f)).2 ((congrArg V.valuation ((c1.2.2.1 f.1).trans (congrArg (T.ev y) z))).trans o.2).not_lt⟩) fun f o => (k (a y τ c1 f - a y' τ' c2 f)).1
          ((congrArg IsUnit (map_sub (reduce_power_series V) _ _)).mpr o) ((congrArg V.valuation ((map_sub constantCoeff (τ f.1) (τ' f.1)).trans
            (congrArg₂ (· - ·) (c1.2.2.1 _) (c2.2.2.1 _)))).trans_lt (cg.2.2 _ f.2))
    exact (smod_iff_pow_dvd_sub (a y τ c1 ⟨f, q⟩ - a y' τ' c2 ⟨f, q⟩)).2 ((map_sub _ _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun this _)))
  have h_loc_24186 : ∀ c : m.A V ⊤, WeightedIrreducibilityBounds V (τ (Φ c.1) - τ' (Φ c.1)) := fun c => by
    obtain ⟨a, b, z, q⟩ := exists_valuation_extension_adjoin R (φ (r c))
    refine ((weighted_irreducibility_mul_iff (compatible_ring_lift_subst (m1 c).1 (dot_product_singleton_words c).1) (ist_101 b).1).1 ?_).resolve_right fun o => z ((R.1 b).2 ((ist_101 b).2.1 o))
    convert weighted_bounds_subst (jacobian_criterion_add (weighted_bounds_subst ((m1 c).2 a b q) ((dot_product_singleton_words c).2 a b q)) (u _ a.2)) (weighted_bounds_mul (u _ b.2) (dot_product_singleton_words c).1) using 1
    simp only [map_sub, map_mul]
    ring
  obtain ⟨K, π, t, transfer_definable_iff_from_distinguished_model, g_of_lefschetz_and_symmetric_operators⟩ := G.2
  obtain ⟨w, tez_100, twm_100⟩ := gp T m V p G y I τ c1
  have st : ∀ f ∈ m.B V A, WeightedIrreducibilityBounds V (τ f) → ∀ γ ∈ m.Γ, WeightedIrreducibilityBounds V (τ (T.ρ γ f)) := fun f q o γ a => (twm_100 _ (e1 _ _ _ c1 _ (l'.trace_span_of_paired_scalars V a q))).2.1
    (ext_apply_inclusion (T.ρ γ).toRingEquiv f ▸ (dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3 w _ _).1 (cn T m V K π t p G.1 transfer_definable_iff_from_distinguished_model g_of_lefschetz_and_symmetric_operators cp A l.1 l.2.1 e w _ tez_100 (tez_100.exi_108 a) f q
      ((twm_100 f (e1 _ _ _ c1 f q)).2.2 o)))
  have := m.lie_germ_compatible l.1
  have := Fintype.ofFinite (m.lie_germ_condition A)
  have := (CharP.charP_iff_prime_eq_zero G.1).2 ((map_natCast r p).symm.trans ((R.1 _).2 g_of_lefschetz_and_symmetric_operators.mem_linearized_chart_top))
  obtain ⟨ε, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_valuation_separator_3 G l e cg.1 r1
  obtain ⟨a₀, n⟩ : ∃ a, r a ∉ φ.range := not_forall.1 fun o => pf.ins.2 fun b => (R.2 b).elim fun a ⟨a', q⟩ =>
    q ▸ φ.fieldRange.div_mem (o a) (o a')
  obtain ⟨x, hx⟩ : ∃ x : m.lie_germ_condition A × Fin p → T.R, ∀ j, x j = a₀.1 ^ j.2.1 * T.ρ j.1.out.1 ε := ⟨_, fun _ => rfl⟩
  have h_mem_1595 : ∀ j, x j ∈ m.B V A := fun j => hx j ▸ mul_mem (pow_mem (norm_bound_operator_action a₀.2) _) (l'.trace_span_of_paired_scalars V j.1.out.2 s1)
  have ind : ∀ c : m.lie_germ_condition A × Fin p → m.A V ⊤, WeightedIrreducibilityBounds V (τ (∑ j, Φ (c j).1 * x j)) → ∀ j, c j ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ := fun c o j => by
    obtain ⟨b, z, q⟩ := exists_common_reduction_denominator R fun j => φ (r (c j))
    choose a q using q
    have o : WeightedIrreducibilityBounds V (τ (∑ j, (a j).1 * x j)) := by
      convert weighted_bounds_subst (weighted_bounds_mul o (ist_101 b).1) (cont_diff_at_sum_smul fun j (_ : j ∈ Finset.univ) => weighted_bounds_mul ((m1 _).2 _ b (q j)) (e1 _ _ _ c1 _ (h_mem_1595 j))) using 1
      simp only [map_sum, map_mul, map_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    let M : Matrix (m.lie_germ_condition A) (m.lie_germ_condition A) (complex_power_series_subring V _) := fun i j => ⟨_, compatible_lift_iff_mem_range.1 (e1 _ _ _ c1 _ (l'.trace_span_of_paired_scalars V (i.out⁻¹ * j.out).2 s1))⟩
    let d : m.lie_germ_condition A → complex_power_series_subring V _ := fun j => ⟨_, compatible_lift_iff_mem_range.1 (ist_101 (∑ i, a (j, i) * a₀ ^ i.1)).1⟩
    have k : ∀ F : complex_power_series_subring V (Fin (T.n + 1)), constantCoeff (reduce_power_series V F) = 0 ↔ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [residue_series_map]
      exact (residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
    have := congrFun (eq_zero_of_mulVec_eq_zero (M := M.map (reduce_power_series V)) (v := reduce_power_series V ∘ d) (fun z => by
      have := congrArg constantCoeff z
      rw [RingHom.map_det, ← IsDiag.diagonal_diag (A := RingHom.mapMatrix _ _) fun i j n => (k (M i j)).2 (c1.2.2.1 _ ▸ mul_vec_eq_zero_of_det_ne_zero _
        (i.out⁻¹ * j.out).2 fun o => n (Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 o))), det_diagonal, map_zero] at this
      obtain ⟨i, -, o⟩ := Finset.prod_eq_zero_iff.1 this
      exact ((k (M i i)).1 o).ne (by simpa [M, c1.2.2.1] using s2)) (funext fun i => ((reduce_power_series V).map_mulVec M d i).symm.trans ((smod_iff_pow_dvd_sub _).1 (by
        convert st _ (sum_mem fun j _ => mul_mem (norm_bound_operator_action (a j).2) (h_mem_1595 j)) o _ i.out⁻¹.2 using 1
        simp only [mulVec, dotProduct, M, d, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow, Fintype.sum_prod_type,
          map_sum, map_mul, map_pow, hx, m.mem_of_mem_function_space (a _).2 _ i.out⁻¹.2, m.mem_of_mem_function_space a₀.2 _ i.out⁻¹.2, Finset.mul_sum, AlgEquiv.mul_apply]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j _ => by ring)))) j.1
    have := (R.1 _).2 ((ist_101 _).2.1 ((smod_iff_pow_dvd_sub (d j.1)).2 this))
    simp only [map_sum, map_mul, map_pow, ← q, mul_right_comm _ (r b), ← Finset.sum_mul] at this
    exact (R.1 _).1 (coeff_eq_zero_of_power_relation_1 φ G.1 (pf.ins.1 _) n (fun i => r (c (j.1, i))) ((mul_eq_zero.1 this).resolve_right z) j.2)
  refine ⟨h1, h2, fun f q => by_contra fun ne => ?_⟩
  have fx : ∀ j, Φ.symm (x j) ∈ T.exists_base_coordinates_of_galois_stable_line (m.Γ ⊓ exists_alg_equiv_of_fixed_values g⁻¹ A) := fun j a o => Φ.injective (by
    rw [realization_intertwines_conjugate_action pf.pb, Φ.apply_symm_apply, (m.sum_smul_div_pow_mem.1 (h_mem_1595 j)).1 _ (by simpa using o.2)])
  have n0 := m.op.2 A l.1
  obtain ⟨c, z, j, o⟩ := exists_nontrivial_integral_dependence G ((T.up _ m.op.1).2.1 _ ((T.up _ ((T.up _ l.1).2.2 g)).1 (exists_alg_equiv_of_fixed_values g⁻¹ A) (by
    rintro _ ⟨a, o, rfl⟩; simpa [mul_assoc] using o))) (Sum.elim (fun j => Φ.symm (x j)) fun j => Φ.symm (x j) * f)
    (Sum.rec fx fun j => (ThetaLevelHypotheses _).mul_mem (fx j) fun a o => (m.sum_smul_div_pow_mem.1 q).1 a (by
      simpa [mul_assoc] using galois_valuation_estimate _ o.2 (by simpa [mul_assoc] using o.1))) (by
    have k : (exists_alg_equiv_of_fixed_values g⁻¹ A).relIndex (exists_alg_equiv_of_fixed_values g⁻¹ m.Γ) = A.relIndex m.Γ := by
      rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (MulEquiv.surjective _)]
    rw [Subgroup.inf_relIndex_left, ← inf_of_le_left (show exists_alg_equiv_of_fixed_values g⁻¹ A ≤ exists_alg_equiv_of_fixed_values g⁻¹ m.Γ from Subgroup.comap_mono l.2.1), ← Subgroup.relIndex_inf_mul_relIndex,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← mul_add]
    exact (Nat.mul_le_mul ((Subgroup.relIndex_le_of_le_right inf_le_left (k.trans_ne n0)).trans k.le) reindex_sigma_of_admissible).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left G.1.one_lt p) (Nat.pos_of_ne_zero n0)))
  have z := congrArg Φ z
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_mul, Φ.apply_symm_apply, map_zero, ← mul_assoc,
    ← Finset.sum_mul] at z
  have k : ∀ c : m.lie_germ_condition A × Fin p → m.A V ⊤, CompatibleRingLift V (τ (∑ j, Φ (c j).1 * x j)) ∧ WeightedIrreducibilityBounds V (τ (∑ j, Φ (c j).1 * x j) - τ' (∑ j, Φ (c j).1 * x j)) :=
    fun c => by
      simp only [map_sum, map_mul, ← Finset.sum_sub_distrib]
      exact ⟨compatible_lift_iff_mem_range.2 (sum_mem fun j _ => compatible_lift_iff_mem_range.1 (compatible_ring_lift_mul (m1 _).1 (e1 _ _ _ c1 _ (h_mem_1595 j)))), cont_diff_at_sum_smul fun j _ => by
        convert jacobian_criterion_add (weighted_bounds_mul (h_loc_24186 (c j)) (e1 _ _ _ c1 _ (h_mem_1595 j))) (weighted_bounds_mul (h_loc_23199 _ (h_mem_1595 j)) (dot_product_singleton_words (c j)).1) using 1
        ring⟩
  obtain ⟨-, shifted_commutator_sandwich_eq_zero⟩ := k fun j => c (.inl j)
  obtain ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := k fun j => c (.inr j)
  have ite_101 := ind fun j => c (.inl j)
  have ite_102 := ind fun j => c (.inr j)
  rw [eq_neg_of_add_eq_zero_left z, ← mul_neg, ← map_neg] at shifted_commutator_sandwich_eq_zero ite_101
  generalize ∑ j, Φ (c (.inr j)).1 * x j = Q at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ite_101 ite_102
  have := ((weighted_irreducibility_mul_iff mul_106 (compatible_ring_lift_subst (h_mem_1951 c2 h2 f q) (h_mem_1951 c1 h1 f q))).1 (by
    convert jacobian_criterion_add shifted_commutator_sandwich_eq_zero (weighted_bounds_mul ad_mul_vec_eq_inclusion_mul_ad_mul_projection (h_mem_1951 c2 h2 f q)) using 1
    simp only [map_mul, map_neg]
    ring)).resolve_right fun o => ne (by
      rw [Valuation.map_sub_swap, ← pf.pb, ← pf.pb, ← c1.2.2.1, ← c2.2.2.1]; exact o 0)
  exact o (Sum.rec (ite_101 ((map_mul τ _ _).symm ▸ weighted_bounds_mul this (h_mem_1951 c1 h1 _ (neg_mem q)))) (ite_102 this) j)

end finite_scale_index.valued_number_field_extension_property
