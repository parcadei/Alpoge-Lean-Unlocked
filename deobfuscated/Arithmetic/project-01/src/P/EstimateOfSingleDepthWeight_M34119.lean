import P.NumberFieldCoordinateConditions_M25323
import P.ExistsQuarticDuplicationMatrix_M30746
set_option autoImplicit false
noncomputable section
namespace ValuedFieldExtensions_3.valuation_tuple_relation
open ValuedFieldExtensions_3.DifferentialGeneratingSystem hiding BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily uniform_valuative_condition holds_in_bounded_towers prime_power_window_extension_condition valuation_lifting_condition_15 local_coordinate_bound_of_large_subset Num_100 Isr_100 bounded_product_principle period_tuple_condition prime_field_principle polynomial_degree_condition_11 projection_growth_bound valuation_controlled_spanning_set valuation_subextension_condition valuation_tower_condition_2
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule Finset
namespace PeriodGrowthBounds
open DifferentialGeneratingSystem.PeriodGrowthBounds
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {W : ValuationSubring K} {a b : K} {f : ι → K}
def ρ (W : ValuationSubring K) : W →+* RationalSymplecticTransport W := IsLocalRing.residue W
theorem uniform_points_of_chart_data (h : a ∈ W) : derivation_residue_set W a = ρ W ⟨a, h⟩ := dif_pos h
theorem derivation_residue_set_mul (h : a ∈ W) (h' : b ∈ W) : derivation_residue_set W (a * b) = derivation_residue_set W a * derivation_residue_set W b := by
  rw [uniform_points_of_chart_data h, uniform_points_of_chart_data h', uniform_points_of_chart_data (mul_mem h h'), ← map_mul]; rfl
theorem residue_action_one : derivation_residue_set W 1 = 1 := (uniform_points_of_chart_data (one_mem W)).trans (map_one (ρ W))
theorem residue_pow_1 (h : a ∈ W) (n : ℕ) : derivation_residue_set W (a ^ n) = derivation_residue_set W a ^ n := by rw [uniform_points_of_chart_data h, uniform_points_of_chart_data (pow_mem h n), ← map_pow]; rfl
theorem residue_finset_sum_1 (h : ∀ i, f i ∈ W) : derivation_residue_set W (∑ i, f i) = ∑ i, derivation_residue_set W (f i) := by
  rw [sum_congr rfl fun i _ => uniform_points_of_chart_data (h i), ← map_sum, uniform_points_of_chart_data (sum_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem residue_prod (h : ∀ i, f i ∈ W) : derivation_residue_set W (∏ i, f i) = ∏ i, derivation_residue_set W (f i) := by
  rw [prod_congr rfl fun i _ => uniform_points_of_chart_data (h i), ← map_prod, uniform_points_of_chart_data (prod_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem residue_map_surjective (x : RationalSymplecticTransport W) : ∃ a ∈ W, derivation_residue_set W a = x :=
  let ⟨a, e⟩ := IsLocalRing.residue_surjective (R := W) x
  ⟨a.1, a.2, (uniform_points_of_chart_data a.2).trans e⟩
theorem image_quadratic_set_eq (h : ∀ i, f i ∈ W) (N : ℕ) : derivation_residue_set W '' quadratic_form_smul_sub f N = quadratic_form_smul_sub (derivation_residue_set W ∘ f) N := by
  rw [quadratic_form_smul_sub, Set.image_image]
  exact Set.image_congr fun α _ => (residue_prod fun i => pow_mem (h i) _).trans (prod_congr rfl fun i _ => residue_pow_1 (h i) _)
theorem bounded_product_ring_of_embedding [Algebra 𝕜 L] [BoundedProductRing 𝕜 L] [Algebra 𝕜 K] (φ : K →ₐ[𝕜] L) (f : ι → K)
    (h : ∀ a, φ a ∈ IntermediateField.adjoin 𝕜 (Set.range (φ ∘ f))) : BoundedProductRing 𝕜 K :=
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  { fg := ⟨(Set.finite_range f).toFinset, eq_top_iff.2 fun a _ => by
      obtain ⟨b, m, e⟩ := (IntermediateField.adjoin_map 𝕜 _ φ).ge (Set.range_comp φ f ▸ h a)
      rw [Set.Finite.coe_toFinset]
      exact φ.injective e ▸ m⟩
    reg := fun a g =>
      let ⟨q, e⟩ := IntermediateField.mem_bot.1 (BoundedProductRing.reg (φ a) (g.algHom φ))
      IntermediateField.mem_bot.2 ⟨q, φ.injective ((φ.commutes q).trans e)⟩ }
end PeriodGrowthBounds
open PeriodGrowthBounds DifferentialGeneratingSystem.PeriodGrowthBounds
theorem estimate_of_single_depth_weight (exists_map_of_projective_relations : prime_power_window_extension_condition 𝕜) (valuation_lifting_condition_holds_1 : valuation_lifting_condition_15 𝕜) : period_tuple_condition 𝕜 := by
  intro W R L σ _ _ _ _ _ z D s G I H fr s0 evaluate_relation_family bounded_degree_functions
  obtain ⟨K, _, _, _, _, y, fd, _, hy, hK⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra K L) (_ : Algebra 𝕜 K) (_ : IsScalarTower 𝕜 K L)
      (y : σ → K), FiniteDimensional K L ∧
      Algebra.IsSeparable K L ∧ algebraMap K L ∘ y = z ∧ ∀ a, algebraMap K L a ∈ IntermediateField.adjoin 𝕜 (Set.range z) :=
    ⟨IntermediateField.adjoin 𝕜 (Set.range z), _, _, _, inferInstance, fun i => ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fr.fin, fr.sep, rfl, fun a => a.2⟩
  have := bounded_product_ring_of_embedding (IsScalarTower.toAlgHom 𝕜 K L) y (hy ▸ hK :)
  have := bounded_product_ring_of_embedding (Algebra.ofId 𝕜 L) (0 : σ → 𝕜) fun a => IntermediateField.algebraMap_mem _ a
  obtain ⟨n, m, m', du⟩ := exists_dual_coordinate_expansion (k := K) (L := L)
  obtain ⟨U, fU, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ : ∃ U : Submodule 𝕜 L, U.FG ∧ G ≤ U ∧ (∀ r ∈ I, H r ≤ U) ∧ 1 ∈ U ∧ ∀ l, m l ∈ U ∧ m' l ∈ U :=
    ⟨G ⊔ I.sup H ⊔ span 𝕜 (insert 1 (Set.range m ∪ Set.range m')), (evaluate_relation_family.sup (fg_finset_sup I H fun r _ => bounded_degree_functions r)).sup
      (fg_span (((Set.finite_range m).union (Set.finite_range m')).insert 1)), le_sup_of_le_left le_sup_left,
      fun r h => le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup h)), mem_sup_right (subset_span (.inl rfl)),
      fun l => ⟨mem_sup_right (subset_span (.inr (.inl ⟨l, rfl⟩))), mem_sup_right (subset_span (.inr (.inr ⟨l, rfl⟩)))⟩⟩
  obtain ⟨d, e, d0, -, hd⟩ := den ((fU.mul (fU.mul fU)).map ((Algebra.linearMap K L ∘ₗ
    Algebra.trace K L).restrictScalars 𝕜)) (by rintro _ ⟨x, -, rfl⟩; exact hK _)
  refine ⟨(Q 𝕜 z (e * 3) * U).map (LinearMap.mulLeft 𝕜 (d⁻¹ ^ 3)), ((fg_span (finite_quadratic_form_smul_sub _ _)).mul fU).map _, ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := exists_map_of_projective_relations W R 𝕜 L
  unfold Num_100
  filter_upwards [a1, (exists_map_of_projective_relations W R K L).1, (valuation_lifting_condition_holds_1 W R K L).1 fd, a3 _ (finite_quadratic_form_smul_sub z e), eventually_all.2 fun i => R.mem L (z i),
    eventually_all.2 fun i => (R.mem L (m i)).and (R.mem L (m' i)), R.mem L d, R.mem L d⁻¹,
    show {p | p.Prime} ∈ InseparableResidueComparison from mem_inf_of_right (mem_principal_self _)]
    with p ⟨_, c1, c2⟩ ⟨⟨o⟩, curve_point_vanishing_of_fiber_hypotheses, _⟩ evr_100 blm_100 wz transport_cartan_weight wd h_arg_6776 hp o' C hC j r hr q g hg
  obtain ⟨def_100, par_102⟩ := @evr_100 o
  have : FiniteDimensional (RationalSymplecticTransport (W K p)) (RationalSymplecticTransport (W L p)) := Module.finite_of_finrank_pos (def_100 ▸ Module.finrank_pos)
  have t0 : ∀ a ∈ W L p, algebraMap K L (Algebra.trace K L a) ∈ W L p ∧
      o.β (Algebra.trace _ _ (derivation_residue_set (W L p) a)) = derivation_residue_set _ (algebraMap K L (Algebra.trace K L a)) := fun a h =>
    ⟨o.bounded_rename_monomial_mul_var.1.ge (par_102 a h).1, (congrArg o.β (par_102 a h).2).trans (o.bounded_rename_monomial_mul_var.2 _)⟩
  have combine_algebra_blocks : ∀ {V : Submodule 𝕜 L} {x}, x ∈ V → derivation_residue_set _ x ∈ disjoint_average_norm_dist_bounds (W 𝕜 p) (W L p) V := fun h => subset_span ⟨_, h, rfl⟩
  have local_congruence_of_intertwining : ∀ {V : Submodule 𝕜 L}, V ≤ U → disjoint_average_norm_dist_bounds (W 𝕜 p) (W L p) V ≤ disjoint_average_norm_dist_bounds _ _ U := fun h => span_mono (Set.image_mono h)
  have := exists_quartic_duplication_matrix (τ := o.β.toAddMonoidHom.comp (Algebra.trace (RationalSymplecticTransport (W K p)) (RationalSymplecticTransport (W L p))).toAddMonoidHom) (d := derivation_residue_set _ d) (e := e) hp hC.lin
    hC.mon hC.gen o.β.range (by
      rintro _ ⟨c, rfl⟩ x
      exact (congrArg o.β (map_smul (Algebra.trace _ _) c x)).trans (map_mul _ _ _))
    (fun x => (congrArg o.β (trace_frobenius hp x)).trans (map_pow _ _ _)) (fun x => ⟨_, rfl⟩) (fun i => ⟨_, (o.bounded_rename_monomial_mul_var.2 (y i)).trans (congrArg _ (congrFun hy i))⟩)
    (m := derivation_residue_set _ ∘ m) (m' := derivation_residue_set _ ∘ m') (fun x => by
      obtain ⟨x, h, rfl⟩ := residue_map_surjective x
      have t := fun l => t0 _ (mul_mem (transport_cartan_weight l).1 h)
      refine ((congrArg _ (du x)).trans (residue_finset_sum_1 fun l => mul_mem (t l).1 (transport_cartan_weight l).2)).trans (sum_congr rfl fun l _ => ?_)
      rw [derivation_residue_set_mul (t l).1 (transport_cartan_weight l).2, ← (t l).2, derivation_residue_set_mul (transport_cartan_weight l).1 h]; rfl)
    (residue_action_one (W := W L p) ▸ combine_algebra_blocks triple_sub_one_mul_eq_zero) (fun l => ⟨combine_algebra_blocks (u4 l).1, combine_algebra_blocks (u4 l).2⟩) (fun a h b h' c h'' => by
      obtain ⟨a, i, w, rfl⟩ := (a2 p U a).1 h
      obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
      obtain ⟨c, i'', w'', rfl⟩ := (a2 p U c).1 h''
      have t := t0 _ (mul_mem w (mul_mem w' w''))
      rw [← derivation_residue_set_mul w' w'', ← derivation_residue_set_mul w (mul_mem w' w''), Q, ← image_quadratic_set_eq wz, ← blm_100.1]
      have := combine_algebra_blocks (hd (algebraMap K L (Algebra.trace K L (a * (b * c)))) ⟨_, mul_mem_mul i (mul_mem_mul i' i''), rfl⟩)
      rw [derivation_residue_set_mul wd t.1, ← t.2] at this
      exact this)
    (show j ≤ p by nlinarith) (mul_le_mul' (pow_le_pow_left' (local_congruence_of_intertwining u1) j) (local_congruence_of_intertwining (mem_subfield_of_algebraic_sequence r hr)) hg)
  obtain ⟨x, i, w, v⟩ := (a2 p (Q 𝕜 z (e * 3) * U) _).1 (mul_le.2 (fun a h b h' => by
    rw [Q, ← image_quadratic_set_eq wz] at h
    obtain ⟨a, i, w, rfl⟩ := (a2 p (Q 𝕜 z (e * 3)) a).1 (span_mono (Set.image_mono subset_span) h)
    obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
    exact derivation_residue_set_mul w w' ▸ combine_algebra_blocks (mul_mem_mul i i')) this)
  exact ⟨_, ⟨x, i, rfl⟩, (derivation_residue_set_mul (pow_mem h_arg_6776 3) w).trans (by
    rw [v, residue_pow_1 h_arg_6776, ← mul_assoc, ← mul_pow, ← derivation_residue_set_mul h_arg_6776 wd, inv_mul_cancel₀ d0, residue_action_one, one_pow, one_mul])⟩
end ValuedFieldExtensions_3.valuation_tuple_relation
