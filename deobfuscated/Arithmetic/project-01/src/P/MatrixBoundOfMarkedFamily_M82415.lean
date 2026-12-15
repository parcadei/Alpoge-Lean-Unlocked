import P.AtlasReductionPrinciple_M28501
import P.ExistsRightInverseMinorBound_M06496
import P.PolynomialExpressionBoundMapOfMonomial_M49510
import P.DifferentialGeneratingSystem_M22220
import P.ExistsAlgClosedValuationExtension_M84019
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter SmoothHypersurfaces_1 ProjectiveVarieties_1.UltrametricEstimates ProjectiveVarieties_1.B ProjectiveVarieties_1.B.ExtensionValuation_1 IntermediateField w_arith.dyadic_derivation_condition
namespace ProjectiveVarieties_1.D

theorem matrix_bound_of_marked_family : ReductionAndAtlasHypotheses → bombieri_lang_conjecture → global_valuation_condition → MarkedSubalgebraFamily → valuation_bounds_for_polynomial_derivations := by
  intro padic_complex_valuation_partial_deriv cp affine_lie_morphism_of_torsion_fixed hp K ι _ _ _ s p m x ψ τ f _ definable_formula_forall_of_reindex _ hF δ du
  classical
  have integral_projection_criterion : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → ∀ u ∈ adjoin ℚ (Set.range τ), ∀ a,
      D a u = δ a u ∧ δ a u ∈ adjoin ℚ (Set.range τ) := fun D d u h a => by
    obtain ⟨c, c1, c2⟩ := scaled_corrections_mem_valuation_subring.value_direct_sum_ge_log_card h
    have e : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → D a u = c a := fun D d => by simpa [d] using c2 K (.id K) (D a)
    rw [e D d, e δ du]
    exact ⟨rfl, c1 a⟩
  obtain ⟨J, blo_104⟩ : ∃ J : {u : Fin p → K // complement_jacobian δ u ≠ 0 ∧ ∀ i, u i ∈ adjoin ℚ (Set.range τ)} → K, ∀ u, J u = complement_jacobian δ u := ⟨_, fun _ => rfl⟩
  have complex_block_matrix : ∀ u, J u ≠ 0 := fun u => (blo_104 u).trans_ne u.2.1
  have h_mem_1601 : ∀ u, J u ∈ adjoin ℚ (Set.range τ) := fun u => by
    rw [blo_104, complement_jacobian, Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => div_mem (integral_projection_criterion δ du _ (u.2.2 i) _).2 (u.2.2 i))
  have fr : ∀ O : ValuationSubring K, Over ℚ O → ∃ u ξ, ξ ≠ 0 ∧ ξ ∈ O ∧ (∀ a, f * tendsto_of_flat_valuation_transfer τ a / (J u * ξ) ^ m ∈ O) ∧
      (Num_100 ψ O x → O.valuation ξ < 1 ∨ ∀ i, O.valuation (u.1 i) = 1) := fun O o => by
    obtain ⟨ρ, ⟨q, z, t, z0, e, l⟩, hρ⟩ := hF O o
    obtain ⟨u, D, u1, d1, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum⟩ := affine_lie_morphism_of_torsion_fixed ℚ K O _ p _ (Finset.univ.image z) o (FieldMatrices.is_transcendence_basis_sum_elim τ definable_formula_forall_of_reindex)
    replace d1 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := d1
    obtain ⟨I, n, hI⟩ := FieldMatrices.exi_138 O o (Matrix.of t) (Matrix.of fun i b => D b (z i) / z i) (Matrix.ext fun a b => by
      rw [Matrix.one_apply, Matrix.mul_apply]
      exact ((e (D b) a).symm.trans (d1 b a)).trans (if_congr eq_comm rfl rfl)) ρ l
    rw [← Matrix.det_transpose, show ((Matrix.of fun i b => D b (z i) / z i).submatrix I id).transpose.det = complement_jacobian D fun i => z (I i) from rfl] at n hI
    obtain ⟨deriv_eq_sub_base_value, tensor_valuation_bound⟩ := derivation_coordinate_eq_sum (fun i => z (I i)) fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [show complement_jacobian D u = complement_jacobian δ u from congrArg Matrix.det (Matrix.ext fun a i => congrArg (· / u i) (integral_projection_criterion D d1 _ (u1 i) a).1)] at eventually_eq_of_equal_invariants deriv_eq_sub_base_value tensor_valuation_bound
    have v0 := O.valuation.pos_iff.2 eventually_eq_of_equal_invariants
    refine ⟨⟨u, eventually_eq_of_equal_invariants, u1⟩, _, div_ne_zero n eventually_eq_of_equal_invariants, (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le ((div_le_one₀ v0).2 deriv_eq_sub_base_value)), fun i => ?_, fun g =>
      or_iff_not_imp_right.2 fun r => (map_div₀ _ _ _).trans_lt ((div_lt_one₀ v0).2 (tensor_valuation_bound (not_forall.1 r) fun i => (z0 _).2 g))⟩
    rw [blo_104, mul_div_cancel₀ _ eventually_eq_of_equal_invariants]
    exact hI m _ (hρ i)
  have exi_145 : ∀ (O : ValuationSubring K) u ξ a, ξ ≠ 0 → ξ ∈ O → f * tendsto_of_flat_valuation_transfer τ a / (J u * ξ) ^ m ∈ O → f * tendsto_of_flat_valuation_transfer τ a / J u ^ m ∈ O := fun O u ξ a n r h => by
    have := mul_mem h (pow_mem r m)
    rwa [mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero m n)] at this
  have lo : wit_100 τ f := FieldMatrices.hypersurface_bound_of_jacobian _ fun O o => by
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O fun q => o _ (IntermediateField.algebraMap_mem _ q)
    have := mul_mem (exi_145 O u ξ 0 a b (c 0)) (pow_mem (o _ (h_mem_1601 u)) m)
    rwa [div_mul_cancel₀ _ (pow_ne_zero m (complex_block_matrix u)), show tendsto_of_flat_valuation_transfer τ 0 = 1 from rfl, mul_one] at this
  obtain ⟨L, hL⟩ : ∃ L : Subfield K, ∀ y, y ∈ L ↔ wit_100 τ y := ⟨(algebraicClosure (adjoin ℚ (Set.range τ)) K).toSubfield, fun _ => mem_algebraicClosure_iff⟩
  have galois_integral_label : ∀ y ∈ adjoin ℚ (Set.range τ), y ∈ L := fun y h => (hL y).2 (isAlgebraic_algebraMap (⟨y, h⟩ : adjoin ℚ (Set.range τ)))
  have h_loc_18633 : ∀ a, tendsto_of_flat_valuation_transfer τ a ∈ L := Fin.cases (one_mem L) fun a => galois_integral_label _ (subset_adjoin ℚ _ ⟨a, rfl⟩)
  have growth_coordinate_locus : ∀ u a, f * tendsto_of_flat_valuation_transfer τ a / J u ^ m ∈ L := fun u a => div_mem (mul_mem ((hL f).2 lo) (h_loc_18633 a)) (pow_mem (galois_integral_label _ (h_mem_1601 u)) m)
  obtain ⟨s₀, M, H, M0, c₀⟩ := exists_ring_model_of_galois_rat_func padic_complex_valuation_partial_deriv.hypersurface_valuation_condition_4 hp (fun u => Finset.univ.image fun a => (⟨_, growth_coordinate_locus u a⟩ : L)) ∅ fun O o _ => by
    obtain ⟨O', e⟩ := scaled_corrections_mem_valuation_subring.ext L.subtype O
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O' fun q => L.subtype.toRatAlgHom.commutes q ▸ (e _).2 (o q)
    exact ⟨u, Finset.coe_image.trans_le (Set.image_subset_iff.2 fun i _ => (e _).1 (exi_145 O' u ξ i a b (c i)))⟩
  obtain ⟨u₀, -⟩ := fr ⊤ fun _ => trivial
  have ce : ∀ O : ValuationSubring K, ∃ (A A' : Finset K) (n : ℕ) (u : _) (ξ : K), 0 < n ∧ ξ ≠ 0 ∧ ((∀ a ∈ A, a ∈ O) ∧ ∀ b ∈ A', O.valuation b < 1) ∧
      ∀ O' : ValuationSubring K, ((∀ a ∈ A, a ∈ O') ∧ ∀ b ∈ A', O'.valuation b < 1) → ¬ O'.valuation n < 1 → (∀ i, x i ∈ O') →
        (∃ l, ¬ O'.valuation (aeval x (ψ l)) < 1) → ξ ∈ O' ∧ (∀ a, f * tendsto_of_flat_valuation_transfer τ a / (J u * ξ) ^ m ∈ O') ∧ (O'.valuation ξ < 1 ∨ ∀ i, O'.valuation (u.1 i) = 1) := fun O => by
    by_cases c1 : ∃ n : ℕ, 0 < n ∧ O.valuation n < 1
    · obtain ⟨n, a, b⟩ := c1
      exact ⟨∅, {(n : K)}, n, u₀, 1, a, one_ne_zero, by simpa using b, fun O' h r => (r (h.2 _ (Finset.mem_singleton_self _))).elim⟩
    have o : Over ℚ O := exists_level_compatible_map fun n a b => c1 ⟨n, a, b⟩
    by_cases c2 : ∀ i, x i ∈ O
    swap
    · obtain ⟨i, c2⟩ := not_forall.1 c2
      have n0 : x i ≠ 0 := fun z => c2 (z ▸ zero_mem O)
      exact ⟨∅, {(x i)⁻¹}, 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, fun b r => Finset.mem_singleton.1 r ▸ (differential_elimination_bound n0).2 c2⟩,
        fun O' h _ r => ((differential_elimination_bound n0).1 (h.2 _ (Finset.mem_singleton_self _)) (r i)).elim⟩
    by_cases curve_point_vanishing_of_fiber_hypotheses : ∃ l, O.valuation (aeval x (ψ l)) = 1
    swap
    · exact ⟨∅, Finset.univ.image fun l => aeval x (ψ l), 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, Finset.forall_mem_image.2 fun l _ =>
        ((O.valuation_le_one_iff _).2 (aeval_mem_of_rat_mem O o c2 _)).lt_of_ne fun r => curve_point_vanishing_of_fiber_hypotheses ⟨l, r⟩⟩, fun O' h _ _ ⟨l, r⟩ => (r (h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))).elim⟩
    obtain ⟨u, ξ, a, b, c, d⟩ := fr O o
    obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ : ∃ W : Finset K, ξ ∈ W ∧ (∀ a, f * tendsto_of_flat_valuation_transfer τ a / (J u * ξ) ^ m ∈ W) ∧ ∀ i, u.1 i ∈ W ∧ (u.1 i)⁻¹ ∈ W := Eventually.exists (f := atTop) (by
      simp only [eventually_and, eventually_all, eventually_finset_mem_atTop, implies_true, and_self])
    have k : ∀ O' : ValuationSubring K, (∀ a ∈ W.filter (· ∈ O), a ∈ O') → ∀ y ∈ W, y ∈ O → y ∈ O' := fun O' h y r t => h y (Finset.mem_filter.2 ⟨r, t⟩)
    exact ⟨W.filter (· ∈ O), W.filter (O.valuation · < 1), 1, u, ξ, one_pos, a, ⟨fun _ r => (Finset.mem_filter.1 r).2, fun _ r => (Finset.mem_filter.1 r).2⟩, fun O' h _ _ _ =>
      ⟨k O' h.1 _ tez_100 b, fun i => k O' h.1 _ (twm_100 i) (c i), (d ⟨c2, curve_point_vanishing_of_fiber_hypotheses⟩).imp (fun r => h.2 _ (Finset.mem_filter.2 ⟨tez_100, r⟩)) fun r i => (FieldMatrices.bounded_doubled_coordinates _ _).2
        (((FieldMatrices.bounded_doubled_coordinates _ _).1 (r i)).imp_right (And.imp (k O' h.1 _ (analytic_tensor_entry i).1) (k O' h.1 _ (analytic_tensor_entry i).2)))⟩⟩
  choose A A' n u ξ n0 h_loc_24935 c1 c2 using ce
  obtain ⟨s₁, c₁⟩ := cp K _ A A' fun O => ⟨O, c1 O⟩
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset _, s₀ ⊆ S ∧ ∀ O ∈ s₁, u O ∈ S := ⟨s₀ ∪ s₁.image u, Finset.subset_union_left, fun O r => Finset.mem_union_right _ (Finset.mem_image_of_mem _ r)⟩
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ : ∃ T : Finset K, (∀ y ∈ H, y.1 ∈ T) ∧ f ∈ T ∧ (∀ a, tendsto_of_flat_valuation_transfer τ a ∈ T) ∧ (∀ u ∈ S, J u ∈ T ∧ (∀ a, f * tendsto_of_flat_valuation_transfer τ a / J u ^ m ∈ T) ∧ ∀ i, u.1 i ∈ T) ∧
      ∀ O ∈ s₁, ξ O ∈ T ∧ ∀ a, f * tendsto_of_flat_valuation_transfer τ a / (J (u O) * ξ O) ^ m ∈ T := Eventually.exists (f := atTop) (by
    simp only [eventually_and, eventually_all, eventually_all_finset, eventually_finset_mem_atTop, implies_true, and_self])
  have P0 : 0 < ∏ O ∈ s₁, n O := Finset.prod_pos fun O _ => n0 O
  obtain ⟨c, e, he⟩ : ∃ (c : ℕ) (e : Fin c → _), ∀ u ∈ S, ∃ j, e j = u := ⟨_, fun j => S.equivFin.symm j, fun u r => ⟨S.equivFin ⟨u, r⟩, by simp⟩⟩
  refine ⟨c, (∏ O ∈ s₁, n O) * M, fun j => (e j).1, fun j => J (e j), T.filter (· ∈ L), T, by positivity, lo, fun j => ⟨blo_104 _, complex_block_matrix _, (e j).2.2⟩,
    fun g r => (hL g).1 (Finset.mem_filter.1 r).2, fun B F _ _ ev v hT ⟨φ, exi_115⟩ => ?_⟩
  have hB : ∀ y ∈ T, y ∈ L → y ∈ B := fun y a b => hT (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨a, b⟩))
  have ex : ∀ a, ∀ y ∈ B, y ≠ 0 → f * tendsto_of_flat_valuation_transfer τ a / y ^ m ∈ B → v (ev f * ev (tendsto_of_flat_valuation_transfer τ a)) = v (ev (f * tendsto_of_flat_valuation_transfer τ a / y ^ m)) * v (ev y) ^ m := fun a y r n t => by
    rw [← map_pow, ← map_mul, ← ev_mul_congr exi_115 (hB _ t2 ((hL f).2 lo)) (hB _ (matrix_submodule_bound_combined a) (h_loc_18633 a)), show ev y ^ m = ev (y ^ m) from
      ((exi_115 (⟨y, r⟩ ^ m)).trans ((map_pow φ _ m).trans (congrArg (· ^ m) (exi_115 ⟨y, r⟩).symm))).symm, ← ev_mul_congr exi_115 t (pow_mem r m), div_mul_cancel₀ _ (pow_ne_zero m n)]
  have JB := fun u r => hB _ (integral_base_of_positive_level u r).1 (galois_integral_label _ (h_mem_1601 u))
  have chart_repr_eventually_eq_comp := fun u r a => hB _ ((integral_base_of_positive_level u r).2.1 a) (growth_coordinate_locus u a)
  obtain ⟨ar, galois_valuation_estimate⟩ := c₀ (B.comap L.subtype.toRatAlgHom) F (φ.comp (L.subtype.restrict (B.comap L.subtype.toRatAlgHom) B fun _ h => h)) (fun y => ev y) v
    (fun y => exi_115 ⟨y.1, y.2⟩) (fun y r => hB _ (t1 y r) y.2) (by simp)
  refine ⟨fun ha => ?_, fun nonarchimedean_sum_le_one_mul => ⟨?_, fun bounded_polynomial_projection v1 hx ⟨l, hψ⟩ => ?_⟩⟩
  · obtain ⟨g, r, h⟩ := ar ha
    obtain ⟨j, rfl⟩ := he g (S0 r)
    exact ⟨j, fun a => (ex a _ (JB _ (S0 r)) (complex_block_matrix _) (chart_repr_eventually_eq_comp _ (S0 r) a)).trans_le (mul_le_mul_of_nonneg_right ((h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (chart_repr_eventually_eq_comp _ (S0 r) a)).trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left M P0))) (by positivity))⟩
  · obtain ⟨g, r, h⟩ := galois_valuation_estimate nonarchimedean_sum_le_one_mul
    obtain ⟨j, rfl⟩ := he g (S0 r)
    refine ⟨j, fun a => ?_⟩
    rw [map_mul, ex a _ (JB _ (S0 r)) (complex_block_matrix _) (chart_repr_eventually_eq_comp _ (S0 r) a), ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_right (valuation_le_of_dvd nonarchimedean_sum_le_one_mul (Dvd.intro_left _ rfl)) (v.nonneg _)).trans
      (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) (chart_repr_eventually_eq_comp _ (S0 r) a)))
  · obtain ⟨O, o⟩ := exists_alg_closed_valuation_extension B.toSubring φ nonarchimedean_sum_le_one_mul
    have o' : ∀ y ∈ B, (y ∈ O ↔ v (ev y) ≤ 1) ∧ (O.valuation y < 1 ↔ v (ev y) < 1) := fun y r => by rw [exi_115 ⟨y, r⟩]; exact o ⟨y, r⟩
    have h_le_1636 : ∀ y ∈ T, y ∈ O → y ∈ B := fun y a b => by_contra fun r => ((bounded_polynomial_projection y a).resolve_left r).elim fun d z =>
      (differential_elimination_bound fun w : y = 0 => r (w ▸ zero_mem B)).1 ((o' _ d).2.2 (by rw [z, map_zero]; exact one_pos)) b
    obtain ⟨O₁, r, h⟩ := c₁ O
    have h_mem_1595 := fun i => (hx i).1
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := c2 O₁ O h (fun z => ((o' _ (natCast_mem B _)).2.1 z).not_ge ((v1.symm.trans_le (valuation_le_of_dvd nonarchimedean_sum_le_one_mul ((Finset.dvd_prod_of_mem n r).mul_right _))).trans_eq
      (congrArg v ((exi_115 (n O₁)).trans (map_natCast φ _)).symm))) (fun i => (o' _ (h_mem_1595 i)).1.2 (hx i).2)
      ⟨l, fun z => ((o' _ (aeval_mem_of_rat_mem B B.algebraMap_mem h_mem_1595 _)).2.1 z).ne (aeval_comp_on_subring exi_115 h_mem_1595 _ ▸ hψ)⟩
    have r' := S1 _ r
    have evr_100 := h_le_1636 _ (valuation_of_lie_reduction_1 _ r).1 shifted_commutator_sandwich_eq_zero
    have blm_100 := fun a => h_le_1636 _ ((valuation_of_lie_reduction_1 _ r).2 a) (mul_106 a)
    obtain ⟨j, q⟩ := he _ r'
    rw [← q] at r' mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection blm_100
    rcases ad_mul_vec_eq_inclusion_mul_ad_mul_projection with z | z
    · refine ⟨j, ev (ξ O₁), .inl ((o' _ evr_100).2.1 z), fun a => ?_⟩
      rw [ex a _ (mul_mem (JB _ r') evr_100) (mul_ne_zero (complex_block_matrix _) (h_loc_24935 _)) (blm_100 a), ev_mul_congr exi_115 (JB _ r') evr_100]
      exact mul_le_of_le_one_left (by positivity) ((o' _ (blm_100 a)).1.1 (mul_106 a))
    · refine ⟨j, 1, .inr ⟨rfl, fun i => ?_⟩, fun a => ?_⟩
      · have w := o' _ (hB _ ((integral_base_of_positive_level _ r').2.2 i) (galois_integral_label _ ((e j).2.2 i)))
        exact le_antisymm (w.1.1 ((O.valuation_le_one_iff _).1 (z i).le)) (not_lt.1 fun t => (w.2.2 t).ne (z i))
      · rw [mul_one, ex a _ (JB _ r') (complex_block_matrix _) (chart_repr_eventually_eq_comp _ r' a)]
        exact mul_le_of_le_one_left (by positivity) ((o' _ (chart_repr_eventually_eq_comp _ r' a)).1.1 (exi_145 O _ _ a (h_loc_24935 _) shifted_commutator_sandwich_eq_zero (mul_106 a)))
end ProjectiveVarieties_1.D
