import P.ExistsBoundedPolynomialCoefficients_M62121
import P.HomogeneousIdealVanishesSmul_M49144
import P.ValuationBoundLeOfCompatible_M24189
import P.PeriodLatticeTransform_M23627

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.G.IntegralPolynomials_2
open Matrix finite_scale_index.L finite_scale_index.BoundedIntegralSolution MvPolynomial
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n}

variable (D U) in
def nz : RootCorootAxioms D.n := ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin
theorem mem_normalizer_iff_2 {x : complex_coordinate_condition D.n ℚ} : x ∈ nz D U ↔ ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U := by
  simp only [nz, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun u _ => by rw [ad_mul_vec_eq_neg_swap, neg_mem_iff]
theorem mem_normalizer_realification_iff {y : complex_coordinate_condition D.n ℝ} : y ∈ derivation_residue_set (nz D U) ↔ ∀ u ∈ U, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field u ∈ derivation_residue_set U := by
  simp only [L.mem_real_span_of_rational_duals, mem_normalizer_iff_2, linear_map_ad_mul_vec]
  exact ⟨fun h u a φ => h φ u a, fun h φ u a => h u a φ⟩
variable (D U) in
def transfer_invariant_valuation_predicate : RootCorootAxioms (D.n + D.n) := ((nz D U).comap (LinearMap.fst ℚ _ _) ⊓ U.comap (LinearMap.snd ℚ _ _ - LinearMap.fst ℚ _ _)).map (append_linear_map ℚ)
theorem projection_mem_transfer {a b : complex_coordinate_condition D.n ℚ} : bound_succ_of_transfer a b ∈ transfer_invariant_valuation_predicate D U ↔ a ∈ nz D U ∧ b - a ∈ U :=
  ⟨fun ⟨p, h, e⟩ => by
    obtain ⟨rfl, rfl⟩ := (pair_eq_pair_iff_1 p.1 a p.2 b).1 e
    exact h, fun h => ⟨(a, b), h, rfl⟩⟩
theorem mem_graph_residue_iff {a b : complex_coordinate_condition D.n ℝ} : bound_succ_of_transfer a b ∈ derivation_residue_set (transfer_invariant_valuation_predicate D U) ↔ a ∈ derivation_residue_set (nz D U) ∧ b - a ∈ derivation_residue_set U := by
  have e : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ bound_succ_of_transfer a b = bound_succ_of_transfer (φ ∘ a) (φ ∘ b) := fun φ => map_transfer_eq_transfer_map a b φ
  have e' : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (b - a) = φ ∘ b - φ ∘ a := fun φ => funext fun i => φ.map_sub _ _
  simp only [L.mem_real_span_of_rational_duals, e, e', projection_mem_transfer, forall_and]
theorem invariant_valuation_subobject (h : D.Sub U) : (map_polynomial_coefficients_2 D D).Sub (transfer_invariant_valuation_predicate D U) := fun x hx z hz => by
  obtain ⟨a, b, rfl⟩ := exists_split_fin_vector (n := D.n) (n' := D.n) x
  obtain ⟨a', b', rfl⟩ := exists_split_fin_vector (n := D.n) (n' := D.n) z
  obtain ⟨c, d⟩ := projection_mem_transfer.1 hx
  obtain ⟨c', d'⟩ := projection_mem_transfer.1 hz
  have e : ad (local_property_of_uniform_presentations D.L D.L) ℚ (bound_succ_of_transfer a b) *ᵥ bound_succ_of_transfer a' b' = bound_succ_of_transfer (ad D.L ℚ a *ᵥ a') (ad D.L ℚ b *ᵥ b') := by rw [ad_paired_coordinates, block_mul_vec_pair]
  refine e.symm ▸ projection_mem_transfer.2 ⟨mem_normalizer_iff_2.2 fun u hu => ?_, ?_⟩
  · rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (mem_normalizer_iff_2.1 c _ (mem_normalizer_iff_2.1 c' u hu)) (mem_normalizer_iff_2.1 c' _ (mem_normalizer_iff_2.1 c u hu))
  · have : ad D.L ℚ b *ᵥ b' - ad D.L ℚ a *ᵥ a' =
        ad D.L ℚ (b - a) *ᵥ (b' - a') + ad D.L ℚ a *ᵥ (b' - a') - ad D.L ℚ a' *ᵥ (b - a) := by
      rw [ad_mul_vec_eq_neg_swap a', ad_sub_1]
      simp only [sub_mulVec, mulVec_sub]
      abel
    rw [this]
    exact sub_mem (add_mem (h _ d _ d') (mem_normalizer_iff_2.1 c _ d')) (mem_normalizer_iff_2.1 c' _ d)
theorem lie_compatibility_and_sequence_mem {y a b : complex_coordinate_condition D.n ℝ} (h : D.lie_subspace_compatible U y) : bound_succ_of_transfer a b ∈ (map_polynomial_coefficients_2 D D).analytic_sequence_of_auxiliary_hypotheses (transfer_invariant_valuation_predicate D U) (bound_succ_of_transfer y y) ↔ D.lie_subspace_compatible U a ∧ b ∈ D.analytic_sequence_of_auxiliary_hypotheses U a := by
  have m := mem_normalizer_realification_iff.2 h.2.2
  have e : (bound_succ_of_transfer a b - bound_succ_of_transfer y y ∈ derivation_residue_set (transfer_invariant_valuation_predicate D U)) ↔ a ∈ derivation_residue_set (nz D U) ∧ b - a ∈ derivation_residue_set U := by
    rw [transfer_sub, mem_graph_residue_iff, sub_sub_sub_cancel_right, Submodule.sub_mem_iff_left _ m]
  exact ⟨fun k => ⟨⟨((mem_product_domain_iff a b).1 k.1).1, h.2.1, mem_normalizer_realification_iff.1 (e.1 k.2).1⟩, ((mem_product_domain_iff a b).1 k.1).2, (e.1 k.2).2⟩,
    fun k => ⟨(mem_product_domain_iff a b).2 ⟨k.1.1, k.2.1⟩, e.2 ⟨mem_normalizer_realification_iff.2 k.1.2.2, k.2.2⟩⟩⟩
theorem exists_compatible_subspace (lv : F.CanonicalHeights_1) {M : ℕ} (h3 : 3 ∣ M) {y p q : complex_coordinate_condition D.n ℝ} (h : D.lie_subspace_compatible U y) :
    bound_succ_of_transfer p q ∈ mem_of_iterate_smul_relation ((map_polynomial_coefficients_2 D D).norm_kronecker_eq_mul M) ((map_polynomial_coefficients_2 D D).analytic_sequence_of_auxiliary_hypotheses (transfer_invariant_valuation_predicate D U) (bound_succ_of_transfer y y)) ↔
      ∃ a, D.lie_subspace_compatible U a ∧ p ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {a} ∧ q ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U a) := by
  constructor
  · rintro ⟨γ, g, u, hu, e⟩
    obtain ⟨α, c, β, d, rfl⟩ := (mem_block_group_iff lv h3 γ).1 g
    obtain ⟨a, b, rfl⟩ := exists_split_fin_vector (n := D.n) (n' := D.n) u
    obtain ⟨e1, e2⟩ := (pair_eq_pair_iff_1 _ _ _ _).1 (e.trans (arithmetic_action_block_sum α β a b))
    exact ⟨a, ((lie_compatibility_and_sequence_mem h).1 hu).1, ⟨α, c, a, rfl, e1⟩, β, d, b, ((lie_compatibility_and_sequence_mem h).1 hu).2, e2⟩
  · rintro ⟨a, k, ⟨α, c, _, rfl, rfl⟩, β, d, b, hb, rfl⟩
    exact ⟨exi_114 α β, (mem_block_group_iff lv h3 _).2 ⟨α, c, β, d, rfl⟩, bound_succ_of_transfer _ b, (lie_compatibility_and_sequence_mem h).2 ⟨k, hb⟩, (arithmetic_action_block_sum α β _ b).symm⟩

theorem rel (ch : N.analytic_matrix_condition_17) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) (base : absolute_value_hypothesis) (alg : alg_of_size_of_invariant_siegel_quot) : siegel_family_number_field_valuation_condition := by
  intro D M κ _ θ 𝒯 m0 ad_cube_apply_eq_ad_apply B U
  by_cases ex : ∃ y, D.lie_subspace_compatible U y
  swap
  · exact ⟨{1}, 0, fun y h => (ex ⟨y, h⟩).elim, fun p _ q _ a b _ _ =>
      ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim, fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨y, h⟩ := ex
  obtain ⟨r, Θ, 𝒮, E⟩ := base (map_polynomial_coefficients_2 D D) M m0 ad_cube_apply_eq_ad_apply
  have galois_valuation_estimate : (map_polynomial_coefficients_2 D D).lie_subspace_compatible (transfer_invariant_valuation_predicate D U) (bound_succ_of_transfer y y) := L.lie_compatible_of_small_range ⟨(mem_product_domain_iff y y).2 ⟨h.1, h.1⟩, invariant_valuation_subobject h.2.1,
    mem_graph_residue_iff.2 ⟨mem_normalizer_realification_iff.2 h.2.2, by rw [sub_self]; exact zero_mem _⟩⟩
  obtain ⟨T, hT, eT⟩ := (alg _ M _ Θ 𝒮 m0 ad_cube_apply_eq_ad_apply E _ _ galois_valuation_estimate).1.1
  obtain ⟨k, com_109, transform_polynomial_pair⟩ := B.full
  obtain ⟨l, -, even_coordinate_form⟩ := E.full
  have key : ∀ F ∈ T, ∃ f : MvPolynomial (κ ⊕ κ) ℂ, ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      (eval (Sum.elim (a • θ p) (b • θ q)) f = 0 ↔ F (bound_succ_of_transfer p q) = 0) := fun F hF => by
    obtain ⟨j, P, hP, -, rfl⟩ := hT hF
    have exists_valuation_comparison_family : (map_polynomial_coefficients_2 D D).OrthogonalTripotentDecomposition M (k * (l * j)) fun u => eval (Θ u) (P ^ k) := by
      rw [show k * (l * j) = l * (j * k) by ring]
      exact (even_coordinate_form _ _).2 ⟨_, hP.pow k, fun _ _ => rfl⟩
    obtain ⟨N, Q, R, ho, e⟩ := separately_polynomial_bound D.X D.X θ θ (fun p q => eval (Θ (bound_succ_of_transfer p q)) (P ^ k)) (l * j) (l * j)
      (fun q hq => (transform_polynomial_pair _ _).1 (section_pullback_right ch cn lv ad_cube_apply_eq_ad_apply exists_valuation_comparison_family hq)) fun p hp => (transform_polynomial_pair _ _).1 (section_pullback_left ch cn lv ad_cube_apply_eq_ad_apply exists_valuation_comparison_family hp)
    refine ⟨∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i), fun p hp q hq a b a0 exi_122 => ?_⟩
    have : eval (Sum.elim (a • θ p) (b • θ q)) (∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i)) =
        (a * b) ^ (l * j) * eval (Θ (bound_succ_of_transfer p q)) P ^ k := by
      rw [← map_pow, show eval (Θ (bound_succ_of_transfer p q)) (P ^ k) = _ from e p hp q hq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, eval_rename, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, homogeneous_ideal_vanishes_smul (ho i).1, homogeneous_ideal_vanishes_smul (ho i).2, mul_pow]
      ring
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ (mul_ne_zero a0 exi_122)), pow_eq_zero_iff com_109.ne']
  choose! f hf using key
  obtain ⟨𝓡, e⟩ := IsNoetherian.noetherian (Ideal.span (f '' T))
  refine ⟨𝓡, D.dyadic_quadratic_valuation_bound U y, fun x k => (valuation_bound_le_of_compatible h k.1).antisymm (valuation_bound_le_of_compatible k h.1), fun p hp q hq a b a0 exi_122 => ?_⟩
  have s : ∀ S : Set (MvPolynomial (κ ⊕ κ) ℂ), (∀ g ∈ S, eval (Sum.elim (a • θ p) (b • θ q)) g = 0) ↔
      Ideal.span S ≤ RingHom.ker (eval (Sum.elim (a • θ p) (b • θ q))) := fun S =>
    ⟨fun h => Ideal.span_le.2 fun g m => RingHom.mem_ker.2 (h g m), fun h g m => RingHom.mem_ker.1 (h (Ideal.subset_span m))⟩
  refine ((s 𝓡).trans ?_).trans (exists_compatible_subspace lv ad_cube_apply_eq_ad_apply h)
  rw [show Ideal.span (𝓡 : Set _) = Ideal.span (f '' T) from e, ← s, eT, Set.forall_mem_image]
  exact ⟨fun k => ⟨(mem_product_domain_iff p q).2 ⟨hp, hq⟩, fun F hF => (hf F hF p hp q hq a b a0 exi_122).1 (k hF)⟩,
    fun k F hF => (hf F hF p hp q hq a b a0 exi_122).2 (k.2 F hF)⟩

end finite_scale_index.G.IntegralPolynomials_2
