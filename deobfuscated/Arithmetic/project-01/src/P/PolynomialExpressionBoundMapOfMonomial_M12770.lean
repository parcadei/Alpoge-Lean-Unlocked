import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsQuarticDuplicationMatrix_M31107
import P.ExistsBranchedFibersAndPullback_M43940

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.PolynomialCoefficients_15
variable {s N n d a b : ℕ}

theorem polynomial_expression_bound_map_of_monomials {k : Type} [Field k] {f : is_polynomial_map N k} (p : f.IsHomogeneous 1) : ∃ c : Fin N → k, f = ∑ j, C (c j) * X j := by
  have p : f ∈ homogeneousSubmodule (Fin N) k 1 := p
  rw [homogeneousSubmodule_one_eq_span_X] at p
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 p
  exact ⟨c, by simp only [smul_eq_C_mul]⟩

theorem scalar_of_preserves_annihilator (o : ReductionAndAtlasHypotheses) {k : Type} [Field k] [CharZero k] {F : matrix_coordinate_polynomial s N k} (exists_iterate_stable_prime_subset : cone_transform_condition n d a b F) (Y : Matrix (Fin N) (Fin N) k)
    (h : ∀ f ∈ eval_eq_zero_of_mapped_theta_vanishing d F, f.IsHomogeneous d → arithmeticAction_1 Y f ∈ eval_eq_zero_of_mapped_theta_vanishing d F) : ∃ μ : k, Y = μ • (1 : Matrix (Fin N) (Fin N) k) := by
  obtain ⟨G, upper_half_plane_twist, hG⟩ := o.polynomial_continuity_7 s N n d a b k F exists_iterate_stable_prime_subset
  have hh := fun j => (hG _).1 (Submodule.subset_span ⟨j, rfl⟩)
  have eip_100 := (o.analytic_germ_comparison_1 s N d k G fun j => (hh j).2).2.2.2.2.2.2.2.1 Y
  choose c hc using fun j => ValuedPolynomialMaps.update_add_span_eq_add_multiple G j (G j) (sub_mem ((hG _).2 ⟨h _ (hh j).1 (hh j).2, ValuedPolynomialMaps.matrix_action_preserves_homogeneity Y (hh j).2 exists_iterate_stable_prime_subset.pos⟩) (Submodule.subset_span ⟨j, rfl⟩))
  simp only [add_sub_cancel, Function.update_eq_self] at hc
  simp only [hc, ← upper_half_plane_twist] at eip_100
  have z : transform_matrix_polynomial (Y + (-((∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k))) • 1) F = 0 := by
    rw [ValuedPolynomialMaps.matrix_transform_add_smul, ((o.matrix_action_on_polynomial s N k F).2.2.2.1 d exists_iterate_stable_prime_subset.multiadditive_extension).2.2.1, ← mul_assoc, ← map_mul, neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos exists_iterate_stable_prime_subset.pos).ne'), eip_100,
      map_neg, neg_mul, map_sum, Finset.sum_mul, add_neg_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_one, add_mul, one_mul]
  generalize (∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k) = μ at z
  obtain ⟨I, hI⟩ := exists_iterate_stable_prime_subset.trans
  have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => (Y + (-μ) • (1 : Matrix (Fin N) (Fin N) k)) r.1 r.2) (funext fun q =>
    ((o.matrix_action_on_polynomial s N k F).2.2.2.2.2.2.1 _ I q).symm.trans (by rw [z]; rfl))
  refine ⟨μ, ?_⟩
  rw [← add_neg_eq_zero, ← neg_smul]
  exact Matrix.ext fun i j => congrFun this (i, j)

theorem pol_102 (o : ReductionAndAtlasHypotheses) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : matrix_coordinate_polynomial s N k} (exists_iterate_stable_prime_subset : cone_transform_condition n d a b F) : (eval_eq_zero_of_mapped_theta_vanishing d F).IsPrime := by
  obtain ⟨⟨hG, cont_diff_at_smul_fderiv_apply, -⟩, sp, ln, -⟩ := exists_iterate_stable_prime_subset.nice
  have sc := scalar_of_preserves_annihilator o exists_iterate_stable_prime_subset
  have st := o.sat N k (gen (exists_ratio_generators d F))
  have adjoin_image_eq_top_of_base_change := (o.gen N k _ (exists_ratio_generators d F)).1 k (RingHom.id k)
  have pow_100 := fun f => o.radical N _ k _ (exists_ratio_generators d F) cont_diff_at_smul_fderiv_apply f k (RingHom.id k)
  have hI : ∀ f ∈ eval_eq_zero_of_mapped_theta_vanishing d F, ∀ x, power_series_evaluation_condition (gen (exists_ratio_generators d F)) (RingHom.id k) x → eval x f = 0 := fun f hf x hx => ((st.2.2.2.1 k _ x).1.2 hx).2 f hf
  obtain ⟨x₀, h₀⟩ : ∃ x, power_series_evaluation_condition (gen (exists_ratio_generators d F)) (RingHom.id k) x := by
    by_contra hn
    obtain ⟨α, hα⟩ := support_nonempty.2 exists_iterate_stable_prime_subset.ne
    have := (Finset.mem_filter.1 (exists_iterate_stable_prime_subset.multiadditive_extension hα)).2 0
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne exists_iterate_stable_prime_subset.pos.ne')
    exact one_ne_zero (congrFun (sp k (RingHom.id k) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
  obtain ⟨P, e, u, coordinate_components_invariant_1, le, hu, u₀, hs⟩ := split {x | power_series_evaluation_condition (gen (exists_ratio_generators d F)) (RingHom.id k) x} (eval_eq_zero_of_mapped_theta_vanishing d F) hI (fun x x0 h => ⟨x0, fun f hf => h f (st.1 hf)⟩)
    (fun x hx c c0 => (adjoin_image_eq_top_of_base_change _).1.2 ⟨smul_ne_zero c0 hx.1, fun j => (homogeneous_ideal_vanishes_smul (hG j) c x).trans (mul_eq_zero_of_left (((adjoin_image_eq_top_of_base_change x).1.1 hx).2 j) _)⟩) (fun x hx => by
      obtain ⟨ι, κ, h, h1, h2⟩ := cont_diff_at_smul_fderiv_apply k _ x hx
      have h3 : eval x h * eval x (row_100 (exists_ratio_generators d F) ι κ) ≠ 0 := (map_mul (eval x) _ _).symm.trans_ne h2
      obtain ⟨P, coordinate_components_invariant_1, hP⟩ := o.prime_ideal_of_moment_bounds N _ k (exists_ratio_generators d F ∘ ι) κ x (fun i => ((adjoin_image_eq_top_of_base_change x).1.1 hx).2 _) (right_ne_zero_of_mul h3)
      refine ⟨P, coordinate_components_invariant_1, fun f => (hP f).trans ⟨fun ⟨g, g1, g2⟩ => ⟨g, g1, st.1 (Ideal.span_mono (Set.range_comp_subset_range _ _) g2)⟩, fun ⟨g, g1, g2⟩ => ?_⟩⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
      obtain ⟨e, he⟩ := g2 l
      refine ⟨h * (X l ^ e * g), ?_, ?_⟩
      · rw [map_mul, map_mul, map_pow, eval_X]
        exact mul_ne_zero (left_ne_zero_of_mul h3) (mul_ne_zero (pow_ne_zero _ hl) g1)
      · rw [mul_assoc, mul_assoc]
        exact (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ h) (gen (exists_ratio_generators d F ∘ ι)))).2 (Set.forall_mem_range.2 h1) he) h₀
  have : ∀ i, ∃ c : Fin N → k, ∀ x, power_series_evaluation_condition (gen (exists_ratio_generators d F)) (RingHom.id k) x → ∀ l, eval x (u l) * x i = x l ^ e * ∑ j, c j * x j := fun i => by
    obtain ⟨f, p, q⟩ := ln e (fun l => u l * X i) (fun l => (hu l).mul (isHomogeneous_X _ _)) fun l l' => pow_100 _ fun x hx => by
      show eval x _ = 0
      rcases hs x hx with h | h
      · simp [h.2]
      · simp only [map_sub, map_mul, map_pow, eval_X, h]
        ring
    obtain ⟨c, rfl⟩ := polynomial_expression_bound_map_of_monomials p
    exact ⟨c, fun x hx l => by simpa [sub_eq_zero] using hI _ (q l) x hx⟩
  choose Y hY using this
  have frame_residual : ∀ x, power_series_evaluation_condition (gen (exists_ratio_generators d F)) (RingHom.id k) x → (∀ l, eval x (u l) = 0) → ∀ i, ∑ j, Y i j * x j = 0 := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact (mul_eq_zero.1 ((hY i x hx l).symm.trans (by rw [h, zero_mul]))).resolve_left (pow_ne_zero _ hl)
  have mixed_anticommutator_eq_scaled_delta : ∀ x, power_series_evaluation_condition (gen (exists_ratio_generators d F)) (RingHom.id k) x → (∀ l, eval x (u l) = x l ^ e) → ∀ i, ∑ j, Y i j * x j = x i := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact mul_left_cancel₀ (pow_ne_zero e hl) ((hY i x hx l).symm.trans (by rw [h]))
  obtain ⟨μ, hμ⟩ := sc (.of Y) fun f hf hd => pow_100 _ fun x hx => by
    have ev : eval x (arithmeticAction_1 (.of Y) f) = ∑ i, (∑ j, Y i j * x j) * eval x (pderiv i f) := by
      simp only [arithmeticAction_1, map_sum, map_mul, eval_C, eval_X, Matrix.of_apply, Finset.sum_mul, mul_assoc]
    refine ev.trans ?_
    rcases hs x hx with h | h
    · simp [frame_residual x hx h.2]
    · have := congrArg (eval x) hd.sum_X_mul_pderiv
      simpa [mixed_anticommutator_eq_scaled_delta x hx h, hI f hf x hx] using this
  have multiindex_coefficient : ∀ (x : Fin N → k) i, ∑ j, Y i j * x j = μ * x i := fun x i => by
    have : ∀ j, Y i j = (μ • (1 : Matrix (Fin N) (Fin N) k)) i j := fun j => congrFun (congrFun hμ i) j
    simp [this, Matrix.one_apply]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀.1
  have m0 : μ = 0 := (mul_eq_zero.1 ((multiindex_coefficient x₀ l).symm.trans (frame_residual x₀ h₀ u₀ l))).resolve_right hl
  have : eval_eq_zero_of_mapped_theta_vanishing d F = P := le_antisymm le fun p hp => pow_100 p fun x hx => (hs x hx).elim (fun h => h.1 p hp) fun h =>
    (hx.1 (funext fun i => (mixed_anticommutator_eq_scaled_delta x hx h i).symm.trans ((multiindex_coefficient x i).trans (by rw [m0, zero_mul]; rfl)))).elim
  exact this ▸ coordinate_components_invariant_1

theorem up (o : ReductionAndAtlasHypotheses) {K L : Type} [Field K] [Field L] (ψ : K →+* L) (F : matrix_coordinate_polynomial s N K) : eval_eq_zero_of_mapped_theta_vanishing d (map ψ F) = (eval_eq_zero_of_mapped_theta_vanishing d F).map (map ψ) := by
  letI := ψ.toAlgebra
  obtain ⟨⟨ε, -, hε⟩, -⟩ := o.exists_ratio_generators s N d
  have e : exists_ratio_generators d (map ψ F) = eval_eq_zero_of_aeval_eq_zero_of_indep ψ (exists_ratio_generators d F) := funext fun β => MvPolynomial.ext _ _ fun α => by rw [hε, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, coeff_map, hε]
  rw [eval_eq_zero_of_mapped_theta_vanishing, e, ((o.gen N K _ (exists_ratio_generators d F)).2.2.2 L ψ).1]
  exact (o.field N K L _).2.1
end ProjectiveVarieties_1.PolynomialCoefficients_15

namespace ProjectiveVarieties_1
open PolynomialCoefficients_15
theorem irreducible_of_reduction_atlas : ReductionAndAtlasHypotheses → Irred_1 := by
  intro o s N n d a b K _ _ F exists_iterate_stable_prime_subset
  have st := o.sat N K (gen (exists_ratio_generators d F))
  refine ⟨fun f => ⟨fun h => st.2.2.1 _ (Ideal.span_mono ?_) h, fun h => st.2.1.le ((o.sat N K _).2.2.1 _ (Ideal.span_le.2 fun g hg => hg.1) h)⟩, fun k _ φ => ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨st.1 (Ideal.subset_span ⟨j, rfl⟩), exists_iterate_stable_prime_subset.nice.1.1 j⟩
  · haveI : CharZero k := charZero_of_injective_ringHom φ.injective
    have g1 := ((o.finite_field_condition_2 s N n d a b K F).2 k φ).2 exists_iterate_stable_prime_subset
    have g2 := ((o.finite_field_condition_2 s N n d a b k _).2 _ (algebraMap k (AlgebraicClosure k))).2 g1
    have s1 := o.sat N k (gen (exists_ratio_generators d (map φ F)))
    refine ⟨eval_eq_zero_of_mapped_theta_vanishing d (map φ F), ?_, fun f => ?_, fun f hf p => ?_⟩
    · have := pol_102 o g2
      rw [up o] at this
      rw [← (o.field N k (AlgebraicClosure k) (eval_eq_zero_of_mapped_theta_vanishing d (map φ F))).1]
      exact Ideal.comap_isPrime _ _
    · rw [← up o]
      exact ⟨fun h => s1.2.1.ge h, fun h => s1.2.1.le h⟩
    · obtain ⟨c, rfl⟩ := polynomial_expression_bound_map_of_monomials p
      have := g1.nice.2.1 _ (algebraMap k (AlgebraicClosure k)) (fun i => algebraMap k _ (c i)) fun x hx => by
        have := ((s1.2.2.2.1 _ _ x).1.2 hx).2 _ hf
        simpa [eval₂_sum] using this
      exact Finset.sum_eq_zero fun i _ => by rw [(map_eq_zero _).1 (congrFun this i), map_zero, zero_mul]
  · obtain ⟨e, γ, h⟩ := exists_iterate_stable_prime_subset.nice.1.2.2
    exact ⟨e, γ, (st.2.2.2.2.2.1 n a b e γ).2 h⟩
theorem irreducible_of_dehomogenization_bounds : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → Irred_1 := fun o _ => irreducible_of_reduction_atlas o
end ProjectiveVarieties_1
