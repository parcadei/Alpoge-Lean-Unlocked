import P.ExistsHomogeneousAuxiliaryFamily_M40130

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

theorem over_mono {σ : Type} (K : Subfield ℂ) (β : σ →₀ ℕ) : Over K (monomial β 1) :=
  spec_stalk_over_iff.2 ⟨monomial β 1, by simp⟩
theorem complex_point_set_image_subset {A κ ι : Type} (θ : A → κ → ℂ) {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) (K : Subfield ℂ) :
    F.complex_point_set (fun T => compare_compatible_matrix_images α (θ T)) K ⊆ F.complex_point_set θ K := by
  rintro _ ⟨k, P, a, b, rfl⟩
  exact ⟨_, bind₁ (fun i => monomial (α i) 1) P, a.aeval _ fun i => isHomogeneous_monomial _ (h i),
    over_bind b _ fun i => over_mono K _, funext fun T => by simp only [eval_bind_2, eval_monomial_eq_coeff_mul, one_mul]; rfl⟩
theorem coordinate_ratio_mem_1 {κ ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {K : Subfield ℂ} {x : κ → ℂ}
    (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) : compare_compatible_matrix_images α x i / compare_compatible_matrix_images α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [homogeneous_coordinate_ratios (compatible_images_preserve_relation h (x := fun k => x k / x c) ⟨x c, hc, funext fun k => (mul_div_cancel₀ _ hc).symm⟩)]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
theorem exists_common_degree (D : dist_le_of_observable_family_close g r M 𝔲) : ∃ N, ∀ i, degree (D.α i) = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
open Classical in
theorem exists_weighted_homogeneous_polynomial {H ι : Type} [Monoid H] (s : Finset ι) (a : ι → ℂ) (ψ : ι → H →* ℂ) (h : ∀ x, ∑ i ∈ s, a i * ψ i x = 0)
    (f) (hf : f ∈ s.image ψ) : ∑ i ∈ s with ψ i = f, a i = 0 :=
  linearIndependent_iff'.1 (linearIndependent_monoidHom H ℂ) _ (fun f => ∑ i ∈ s with ψ i = f, a i) (funext fun x => by
    rw [Finset.sum_apply, Pi.zero_apply, ← h x, ← Finset.sum_fiberwise_of_maps_to fun i => Finset.mem_image_of_mem ψ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]) f hf
def exists_bounded_degree_map (𝔲 : Sub r) (β : is_admissible_complex_matrix g r M →₀ ℕ) : Multiplicative (extend_matrix_subspace ℂ 𝔲) →* ℂ where
  toFun S := ex (sq_box_card_le_pow β S.toAdd.1)
  map_one' := (congrArg ex (map_zero _)).trans ex_zero_2
  map_mul' _ _ := (congrArg ex (map_add _ _ _)).trans (determinant_product_equations_add _ _)
theorem monomial_compatibility_of_equal_maps {β β' : is_admissible_complex_matrix g r M →₀ ℕ} (d : degree β = degree β') (h : exists_bounded_degree_map 𝔲 β = exists_bounded_degree_map 𝔲 β') : monomial_compatibility 𝔲 β β' :=
  auxiliary_family_congr.2 ⟨d, fun S m => by_contra fun n => by
    obtain ⟨k, hk⟩ := exp_ad_and_neg_eq (DFunLike.congr_fun h (.ofAdd ⟨_, Submodule.subset_span
      ⟨_, 𝔲.smul_mem (exists_homogeneous_auxiliary_family β S - exists_homogeneous_auxiliary_family β' S)⁻¹ m, rfl⟩⟩))
    simp only [toAdd_ofAdd, rational_weight_eq_half, ← weight_eq_rational_weight, map_smul, smul_eq_mul] at hk
    rw [← Rat.cast_sub, ← sub_div, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.2 n)] at hk
    have : (1 : ℚ) = 2 * k := by
      have : (1 / 2 : ℚ) = k := by exact_mod_cast hk
      linarith
    norm_cast at this
    omega⟩
theorem eq_zero_of_vanish_on_torus {σ τ : Type} {K : Subfield ℂ} {b : σ → ℂ} (hb : AlgebraicIndependent K b) {R : MvPolynomial (τ ⊕ σ) ℂ}
    (o : Over K R) (h : ∀ t : τ → ℂ, (∀ i, t i ≠ 0) → eval (Sum.elim t b) R = 0) : R = 0 := by
  obtain ⟨Q, rfl⟩ := spec_stalk_over_iff.1 o
  let Φ : MvPolynomial (τ ⊕ σ) K →+* MvPolynomial τ (MvPolynomial σ K) :=
    eval₂Hom (RingHom.comp C C) (Sum.elim X fun i => C (X i))
  have e1 : (eval₂Hom (rename (R := K) Sum.inr).toRingHom fun i => X (Sum.inl i)).comp Φ = RingHom.id _ :=
    ringHom_ext (fun a => by simp [Φ]) (by rintro (i | i) <;> simp [Φ])
  have e2 : ∀ t, ((eval t).comp (map (aeval b).toRingHom)).comp Φ = (eval (Sum.elim t b)).comp (map K.subtype) :=
    fun t => ringHom_ext (fun a => by simp [Φ]; rfl) (by rintro (i | i) <;> simp [Φ])
  have : Φ Q = 0 := map_injective (aeval b).toRingHom hb (by
    rw [map_zero]
    exact funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun t ht =>
      (RingHom.congr_fun (e2 t) Q).trans ((h t fun i => ht i trivial).trans (map_zero _).symm))
  rw [show Q = 0 from (RingHom.congr_fun e1 Q).symm.trans (by rw [RingHom.comp_apply, this, map_zero]), map_zero]
theorem exists_nonzero_comparison_coordinate {κ ι : Type} [Fintype ι] (A B : ι → κ →₀ ℕ) (h : ∀ i, degree (A i) = degree (B i)) :
    ∃ (α : Option ι → κ →₀ ℕ) (N : ℕ), (∀ i, degree (α i) = N) ∧ ∀ x, (∀ i, local_congruence_of_intertwining x (B i) ≠ 0) →
      compare_compatible_matrix_images α x none ≠ 0 ∧ ∀ i, compare_compatible_matrix_images α x (some i) / compare_compatible_matrix_images α x none = local_congruence_of_intertwining x (A i) / local_congruence_of_intertwining x (B i) := by
  classical
  refine ⟨fun o => o.elim (∑ i, B i) fun i => A i + ∑ j ∈ Finset.univ.erase i, B j, degree (∑ i, B i), ?_, fun x n =>
    ⟨(local_character_sum _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i), fun i => ?_⟩⟩
  · rintro (_ | i)
    · rfl
    · change degree (_ + _) = _
      rw [map_add, h, ← map_add, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  · change local_congruence_of_intertwining x (_ + _) / local_congruence_of_intertwining x (∑ i, B i) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), monomial_eval_add, monomial_eval_add,
      mul_div_mul_right _ _ ((local_character_sum _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i))]
theorem rank_option_coordinates (hR : weierstrass_rational_function_3) (K : Subfield ℂ) {n : ℕ} {y : Option (Fin n) → ℂ} (h : y none = 1) : exi_111 K y ≤ n := by
  have c : y none ≠ 0 := h ▸ one_ne_zero
  have frame_residual : y ≠ 0 := fun e => c (congrFun e _)
  obtain ⟨j, hj⟩ := ((hR _ _ K y y frame_residual frame_residual).1 none c _).1 le_rfl
  simpa [Nat.lt_succ_iff] using Fintype.card_lt_of_injective_of_notMem j (fun a b e => hj.injective (by simp only [e]))
    (b := none) fun ⟨i, e⟩ => hj.transcendental i (by simpa only [e, div_self c] using isAlgebraic_one)

variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (evr_100 : vector_submodule_of_matrix)
include G evr_100 in
theorem ideal_locus_of_small_range {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hg : Num_100 g M c 𝒯) (b : ThetaMonodromyCriterion g r M 𝒯) (uniform_bounds_of_certificates : algebraic_ratio_approximation)
    (D : dist_le_of_observable_family_close g r M 𝔲) {W : Set (WittCoordinateLift (g + r))} (h : ∀ T ∈ W, ∃ 𝔥, SmallRangeSequence 𝔥 T ∧ analytic_sequence_of_auxiliary_hypotheses 𝔥 T ⊆ W) : F.ideal_locus_condition D.θ F.Alg_100 W := by
  obtain ⟨N, hN⟩ := exists_common_degree D
  refine theta_ratio_density_criterion G.f.level_subgroup_1 (fun i T a => (h T a).elim fun _ a => (analytic_theta_coefficient evr_100 a.1.1 _).continuousAt.continuousWithinAt)
    (fun T a => (h T a).elim fun _ a => D.eval_ne_zero_iff_eventually a.1.1) fun T a => ?_
  obtain ⟨𝔥, a, s⟩ := h T a
  refine closure_mono (fun x m => ?_) (uniform_bounds_of_certificates g r M c 𝒯 hg 𝔥 T a)
  exact ⟨s m.1, coordinate_ratio_mem_1 hN (coeff_ne_zero_of_det_transform b m.1.1) m.2⟩

include G l k evr_100 in
theorem valuation_family_of_analytic_certificates (combine_algebra_blocks : admissible_weight) (uniform_bounds_of_certificates : algebraic_ratio_approximation) : valuation_family_scalar_condition := by
  intro g r M c 𝒯 hg 𝔲 D
  classical
  have b := combine_algebra_blocks g r M c 𝒯 hg
  obtain ⟨N, hN⟩ := exists_common_degree D
  have d0 : F.ideal_locus_condition D.θ F.Alg_100 (theta_coordinate_value_pow_four_transform g r) :=
    ideal_locus_of_small_range G evr_100 hg b uniform_bounds_of_certificates D fun T h => ⟨_, ((l.module_condition_1 g r).2.2 T h).1, fun _ a => a.1⟩
  have pu : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ x ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T, HomogeneousEliminationData (D.θ T) (D.θ x) := fun T h x a =>
    (D.sep T h x a.1).2 (mem_orbit_closure_of_mem _ a)
  refine ⟨d0, fun K => ⟨complex_point_set_image_subset _ hN K, fun W => ⟨?_, ?_⟩, fun T hT => ?_⟩, fun γ hγ => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    exact ⟨⟨𝒮, s.trans (complex_point_set_image_subset _ hN K), rfl⟩, fun T h x a =>
      ⟨a.1, fun f m => (vanishes_iff_of_homogeneous_elimination (s m) (pu T h.1 x a)).2 (h.2 f m)⟩⟩
  · rintro ⟨⟨𝒮, s, e⟩, st⟩
    refine ⟨{f ∈ F.complex_point_set D.θ K | ∀ x ∈ W, f x = 0}, fun _ h => h.1, Set.Subset.antisymm
      (fun x h => ⟨(e.le h).1, fun f a => a.2 x h⟩) fun x h => e.ge ⟨h.1, fun f hf => ?_⟩⟩
    obtain ⟨m, P, hP, o, rfl⟩ := s hf
    have ev : ∀ y, eval y P = ∑ β ∈ P.support, P.coeff β * local_congruence_of_intertwining y β := fun y => eval_eq _ _
    have bounded_bilinear_relation_complexity : ∀ β ∈ P.support, degree β = m := fun β a => by_contra fun n => mem_support_iff.1 a (hP.coeff_eq_zero n)
    refine (ev _).trans ((Finset.sum_fiberwise_of_maps_to (fun i => Finset.mem_image_of_mem (exists_bounded_degree_map 𝔲)) _).symm.trans
      (Finset.sum_eq_zero fun f matrix_coordinate_polynomial_of_nondegenerate => ?_))
    obtain ⟨δ, n, n0, hj⟩ := D.gen x h.1 (P.support.filter fun β => exists_bounded_degree_map 𝔲 β = f) fun β a β' a' =>
      monomial_compatibility_of_equal_maps ((bounded_bilinear_relation_complexity _ (Finset.mem_filter.1 a).1).trans (bounded_bilinear_relation_complexity _ (Finset.mem_filter.1 a').1).symm)
        ((Finset.mem_filter.1 a).2.trans (Finset.mem_filter.1 a').2.symm)
    obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.eval_ne_zero_iff_eventually h.1)
    have : Nonempty (Fin D.n) := ⟨i₀⟩
    choose! j hj using hj
    have e1 : ∀ y, eval (D.θ y) (∑ β ∈ P.support with exists_bounded_degree_map 𝔲 β = f, C (P.coeff β) * ∏ i, X (j β i)) =
        (∑ β ∈ P.support with exists_bounded_degree_map 𝔲 β = f, P.coeff β * local_congruence_of_intertwining (co M y) β) * local_congruence_of_intertwining (co M y) δ := fun y => by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β a => ?_
      rw [mul_assoc, ← monomial_eval_add, hj β a, local_character_sum, map_mul, eval_C, map_prod]
      simp only [eval_X]; rfl
    refine (mul_eq_zero.1 ((e1 x).symm.trans (h.2 _ ⟨⟨n, _, IsHomogeneous.sum _ _ _ fun β _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ (fun i => X (j β i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _) _,
      spec_stalk_over_iff.2 ⟨∑ β ∈ P.support with exists_bounded_degree_map 𝔲 β = f, C ⟨P.coeff β, o β⟩ * ∏ i, X (j β i), by simp⟩, rfl⟩,
      fun y hy => (e1 y).trans (mul_eq_zero_of_left (exists_weighted_homogeneous_polynomial _ _ _ (fun S => ?_) f matrix_coordinate_polynomial_of_nondegenerate) _)⟩))).resolve_right (monomial_ne_zero_iff.2 n0)
    rw [← (e.le (st y hy ((mem_product_bottom_iff l D.symm (e.le hy).1).ge ⟨_, S.toAdd.2, rfl⟩))).2 _ hf, ev]
    exact Finset.sum_congr rfl fun β _ => by
      rw [local_congruence_twist_eq_phase_mul l evr_100 (e.le hy).1 (symmetric_of_mem_extended_subspace D.symm S.toAdd.2), mul_assoc, mul_comm (local_congruence_of_intertwining _ _)]; rfl
  · have x0 := coeff_ne_zero_of_det_transform b hT
    have t0 := D.eval_ne_zero_iff_eventually hT
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 t0
    choose cc hcc using (b.off T hT).2
    obtain ⟨Z, int_109⟩ := exists_filtered_section D.symm cc
    replace int_109 := int_109 T hT hcc
    have up : exi_111 K (co M T) ≤ exi_111 K (D.θ T) + Module.finrank ℚ 𝔲 := by
      let y : Option _ → ℂ := fun o => o.elim 1 fun i => local_congruence_of_intertwining (co M T) (Z.β i) / local_congruence_of_intertwining (co M T) (Z.β' i)
      have := (rank_le_of_algebraic_relation k.hRK (x := y) (fun e => one_ne_zero (congrFun e none)) x0 (filtered_section_field_comparison D Z int_109 le_sup_left
        fun i => (div_one (y (some i))).subst (motive := (· ∈ exists_bounded_conjugate_fields (exists_bounded_conjugate_fields K (D.θ T)) y)) (ratio_mem_coordinate_field _ y none (some i)))).trans
          (rank_option_coordinates k.hRK (exists_bounded_conjugate_fields K (D.θ T)) rfl)
      have := (k.hRK _ _ K _ _ t0 x0).2.1
      omega
    refine ⟨rank_le_of_algebraic_relation k.hRK x0 t0 fun i j => is_algebraic_of_mem_2 (coordinate_ratio_mem_1 hN x0 (ratio_mem_coordinate_field K _) i j), up, fun a =>
      eq_of_forall_le_iff fun n => ((((G.f.binary_polynomial_1 _ _ _ _ _ D.model).2 d0 K a T hT).2 c₀ hc).2 n).trans
        ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc n).symm, fun s => up.antisymm ?_⟩
    obtain ⟨j, hj⟩ := ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc _).1 le_rfl
    obtain ⟨α, n, hn, hα⟩ := exists_nonzero_comparison_coordinate (Sum.elim Z.β fun i => D.α (j i)) (Sum.elim Z.β' fun _ => D.α c₀) (by
      rintro (i | i)
      exacts [Z.deg i, (D.hom _ _).1])
    have a0 := (hα (co M T) (by rintro (i | i); exacts [(int_109.2 i).2, hc])).1
    have frame_residual : compare_compatible_matrix_images α (co M T) ≠ 0 := fun e => a0 (congrFun e _)
    obtain ⟨S, h1, h2⟩ := dual_coordinate_sum_smul Z
    rw [add_comm]
    refine (((k.hRK _ _ K _ _ frame_residual frame_residual).1 none a0 _).2 ⟨fun i => some (finSumFinEquiv.symm i),
      AlgebraicIndependent.comp (x := fun i => compare_compatible_matrix_images α (co M T) (some i) / compare_compatible_matrix_images α (co M T) none)
        (algebraic_independent_iff_eval_matrix.2 fun R o e => eq_zero_of_vanish_on_torus hj o fun t ht => ?_) _ finSumFinEquiv.symm.injective⟩).trans
      (rank_le_of_algebraic_relation k.hRK x0 frame_residual fun i j => is_algebraic_of_mem_2 (coordinate_ratio_mem_1 hn x0 (ratio_mem_coordinate_field K _) i j))
    choose a ha using fun i => (⟨_, ex_log_div_two_pi_i (div_ne_zero (ht i) (div_ne_zero (int_109.2 i).1 (int_109.2 i).2))⟩ : ∃ a, ex a = _)
    have m := (h1 _).2 ⟨a, rfl⟩
    have com_124 := local_congruence_twist_eq_phase_mul (M := M) l evr_100 hT (symmetric_of_mem_extended_subspace D.symm m)
    have w := (mem_product_bottom_iff l D.symm hT).ge ⟨_, m, rfl⟩
    obtain ⟨a1, a2⟩ := hα (co M (T + idempotent_glue_mul g (∑ j, a j • S j))) (by
      rintro (i | i) <;> rw [com_124]
      exacts [mul_ne_zero (ex_pow_succ_ne_zero _) (int_109.2 i).2, mul_ne_zero (ex_pow_succ_ne_zero _) hc])
    rw [← theta_polynomial_vanishing_transfer (X := theta_coordinate_value_pow_four_transform g r) (θ := fun x => compare_compatible_matrix_images α (co M x)) ⟨w.1, fun f h => (s w).2 f (complex_point_set_image_subset _ hn K h)⟩
      a1 some o e]
    congr 2
    funext i
    refine .symm ((a2 i).trans ?_)
    rcases i with i | i
    · rw [Sum.elim_inl, Sum.elim_inl, com_124, com_124, h2, add_comm, determinant_product_equations_add, mul_assoc, mul_div_mul_left _ _ (ex_pow_succ_ne_zero _),
        mul_div_assoc, ha]
      exact div_mul_cancel₀ _ (div_ne_zero (int_109.2 i).1 (int_109.2 i).2)
    · exact homogeneous_coordinate_ratios (pu T hT _ w) _ _
  · have fwd : ∀ γ, laurent_series_compatible γ → ∀ f ∈ D.exists_valuation_comparison_family, ∃ f' ∈ D.exists_valuation_comparison_family, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, f T = 0 ↔ f' (arithmeticAction_1 γ.1 T) = 0 := by
      rintro γ hγ _ ⟨m, P, hP, -, rfl⟩
      obtain ⟨e, e0, h⟩ := b.mono
      obtain ⟨π, ζ, h1, h2, h3⟩ := h γ hγ
      choose ι hι using D.perm (π none)
      refine ⟨_, ⟨_, bind₁ (fun i => C (local_congruence_of_intertwining ζ (D.α i))⁻¹ * X (ι i)) P, hP.aeval _ fun i => isHomogeneous_C_mul_X _ _,
        fun _ => trivial, rfl⟩, fun T hT => ?_⟩
      obtain ⟨s, -, hs⟩ := h3 T hT
      have s0 : s ≠ 0 := fun z => coeff_ne_zero_of_det_transform b (matrix_action_mem_of_maps_le G l hγ hT) (funext fun i => by
        simpa [z] using hs (i.1, (π i.1).symm i.2))
      have : (fun i => eval (D.θ (arithmeticAction_1 γ.1 T)) (C (local_congruence_of_intertwining ζ (D.α i))⁻¹ * X (ι i))) = s ^ N • D.θ T := funext fun i => by
        rw [map_mul, eval_C, eval_X, inv_mul_eq_iff_eq_mul₀ (monomial_ne_zero_iff.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
        change local_congruence_of_intertwining _ _ = _ * (_ * local_congruence_of_intertwining _ _)
        rw [hι, monomial_map_domain, ← hN i, ← monomial_smul, ← monomial_mul_1]
        congr 1
        funext k
        rw [← h2 k.1]
        exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)
      simp only [eval_bind_2, this, homogeneous_ideal_vanishes_smul hP]
      simp [s0]
    refine ⟨fun T T' h => ⟨h.1, h.2 ▸ matrix_action_mem_of_maps_le G l hγ h.1⟩, fun T h => ⟨_, h, rfl⟩, fun T h =>
      ⟨_, matrix_action_mem_of_maps_le G l (admissible_inv l hγ) h, by simpa using (inverse_action_action G l (admissible_inv l hγ) h).symm⟩, fun f h =>
        (fwd γ hγ f h).imp fun f' a => ⟨a.1, fun T T' h => h.2 ▸ a.2 T h.1⟩, fun f h =>
        (fwd _ (admissible_inv l hγ) f h).imp fun f' a => ⟨a.1, fun T T' h => ?_⟩⟩
    rw [h.2, a.2 _ (matrix_action_mem_of_maps_le G l hγ h.1), inverse_action_action G l hγ h.1]

end is_admissible_matrix.C
