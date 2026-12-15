import P.AevalPderivPolynomialAeval_M44982

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.field_predicate
open MvPolynomial Matrix W W.IntegralPolynomials_2 polynomial_differential_condition_15.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
def weighted_derivative_sequence (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : ℂ := ∑ i, a (o, i) * x i
def L (a : σ × κ → ℂ) (o : σ) : MvPolynomial κ ℂ := ∑ i, C (a (o, i)) * X i
theorem linear_form_is_homogeneous_3 (a : σ × κ → ℂ) (o : σ) : (L a o).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _
theorem eval_linear_form_1 (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : eval x (L a o) = weighted_derivative_sequence a x o := by
  simp [L, weighted_derivative_sequence]
theorem eval_aeval_eq_eval_weighted_derivative_sequence (a : σ × κ → ℂ) (x : κ → ℂ) (F : MvPolynomial σ ℂ) : eval x (aeval (L a) F) = eval (weighted_derivative_sequence a x) F := by
  simp only [ev_aeval, eval_linear_form_1]
theorem homogeneous_linear_substitution (a : σ × κ → ℂ) {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) : (aeval (L a) F).IsHomogeneous d := by
  exact IntegralCoordinates_3.weighted_homogeneous_aeval (w := 1) (w' := 1) (linear_form_is_homogeneous_3 a) h
theorem residue_comparison_of_homogeneous {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (x : κ → ℂ) : InseparableResidueComparison d fun a => eval (weighted_derivative_sequence a x) F := by
  refine ⟨aeval (fun o => ∑ i, C (x i) * X (o, i)) F, IsHomogeneous.totalDegree_le (IntegralCoordinates_3.weighted_homogeneous_aeval (w := 1) (w' := 1)
    (fun o => IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _) h), fun a => ?_⟩
  rw [ev_aeval]
  exact congrArg (eval · F) (funext fun o => by simp [weighted_derivative_sequence, mul_comm])
theorem ev_algebra_map_mul {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (t : ℂ) (x : σ → ℂ) : eval (t • x) F = t ^ d * eval x F := by
  exact IntegralCoordinates_3.eval_two_scale_of_homogeneous (RingHom.id ℂ) h t x
theorem weighted_derivative_sequence_smul_1 (a : σ × κ → ℂ) (t : ℂ) (x : κ → ℂ) : weighted_derivative_sequence a (t • x) = t • weighted_derivative_sequence a x := by
  funext o
  simp [weighted_derivative_sequence, Finset.mul_sum, mul_left_comm]
theorem continuous_weighted_derivative_sequence (a : σ × κ → ℂ) : Continuous (weighted_derivative_sequence a) := by
  unfold weighted_derivative_sequence; fun_prop

section
omit [Fintype κ]
theorem power_series_map_of_derivations {P : MvPolynomial κ ℂ} (h : bilinear_indexed_matrix Y 1 z P = 0) (j : ℕ) (y : A) (hy : y ∈ Y) : eval (z y) (homogeneousComponent j P) = 0 := by
  refine (cone_coeff_eq_eval_weighted_component Y 1 z P ⟨y, hy⟩ j).symm.trans ?_
  rw [eval_germ_of_proportional_coordinates.1 h]; rfl
theorem homogeneous_vanishing_locus_description : hypersurface_coefficient_family Y 1 z = {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ Y, eval (z y) P = 0) → eval x P = 0} := by
  refine Set.ext fun x => ⟨fun h j P hP h0 => eval_eq_zero_of_mem_hypersurface hP h0 h, fun h P hP => ?_⟩
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun j _ => h j _ (homogeneousComponent_isHomogeneous j P) (power_series_map_of_derivations (cayley_transform_eq_iff.2 hP) j)
theorem restriction_eq_zero_iff_vanishes {P : MvPolynomial κ ℂ} : bilinear_indexed_matrix Y 1 z P = 0 ↔ ∀ x ∈ hypersurface_coefficient_family Y 1 z, eval x P = 0 := by
  exact cayley_transform_eq_iff.trans ⟨fun h x hx => hx P h, fun h x hx => h x fun P hP => hP x hx⟩
theorem local_parameter_nsmul_1 (x : κ → ℂ) (hx : x ∈ hypersurface_coefficient_family Y 1 z) (t : ℂ) : t • x ∈ hypersurface_coefficient_family Y 1 z := by
  rw [homogeneous_vanishing_locus_description] at hx ⊢
  exact fun j P hP h0 => (IntegralCoordinates_3.eval_two_scale_of_homogeneous (RingHom.id ℂ) hP t x).trans (mul_eq_zero_of_right _ (hx j P hP h0))
theorem hypersurface_subset_closure : IsClosed (hypersurface_coefficient_family Y 1 z) := by
  simp only [hypersurface_coefficient_family, Set.ofPred_forall]
  exact isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_eq P.continuous_eval continuous_const
theorem field_range_le_of_ratios_generate {x : κ → ℂ} (hx : x ∈ hypersurface_coefficient_family Y 1 z) : ∃ χ : BoundedProductRing Y 1 z →+* ℂ, ∀ P, χ (bilinear_indexed_matrix Y 1 z P) = eval x P := by
  exact ⟨(bilinear_indexed_matrix Y 1 z).toRingHom.liftOfSurjective bilinear_matrix_surjective ⟨eval x, fun P hP => restriction_eq_zero_iff_vanishes.1 hP x hx⟩, fun P =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ P⟩
end

variable (Y z) in
def CanonicalAnticommutationRelations (a : σ × κ → ℂ) (F : MvPolynomial σ ℂ) : Prop := ∀ x ∈ hypersurface_coefficient_family Y 1 z, eval (weighted_derivative_sequence a x) F = 0
theorem exists_annihilating_coefficient_matrix {a : σ × κ → ℂ} {F : MvPolynomial σ ℂ} : bilinear_indexed_matrix Y 1 z (aeval (L a) F) = 0 ↔ CanonicalAnticommutationRelations Y z a F := by
  simp only [restriction_eq_zero_iff_vanishes, eval_aeval_eq_eval_weighted_derivative_sequence, CanonicalAnticommutationRelations]
variable (Y z) in
def sum_mul_map_sub_sum (a : Option τ × κ → ℂ) (j : τ) : BoundedProductRing Y 1 z := bilinear_indexed_matrix Y 1 z (L a (some j))
variable (Y z) in
def coordinate_linear_map_2 (a : Option τ × κ → ℂ) : Prop := ∀ T, SubspaceDivisorData T → (∀ j, sum_mul_map_sub_sum Y z a j ∈ T) → ∀ x, x ∈ T
theorem eval_substitution_eq_weighted_eval {x : κ → ℂ} {χ : BoundedProductRing Y 1 z →+* ℂ} (h : ∀ P, χ (bilinear_indexed_matrix Y 1 z P) = eval x P) (a : Option τ × κ → ℂ) (F : MvPolynomial τ ℂ) :
    χ (aeval (sum_mul_map_sub_sum Y z a) F) = eval (weighted_derivative_sequence a x ∘ some) F := by
  rw [show aeval (sum_mul_map_sub_sum Y z a) F = _ from (comp_aeval_apply _ (bilinear_indexed_matrix Y 1 z) F).symm, h, ev_aeval]
  simp only [eval_linear_form_1]
  rfl
theorem coordinate_linear_map_2.int {a : Option τ × κ → ℂ} (h : coordinate_linear_map_2 Y z a) : (aeval (sum_mul_map_sub_sum Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.IsIntegral := by
  let _ := (aeval (sum_mul_map_sub_sum Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (BoundedProductRing Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  exact integral_of_subalgebra_generators _ h (MvPolynomial τ ℂ) fun j => ⟨X j, aeval_X _ j⟩
theorem coordinate_linear_map_2.exi_113 {a : Option τ × κ → ℂ} (h : coordinate_linear_map_2 Y z a) (c : τ → ℂ) : {x ∈ hypersurface_coefficient_family Y 1 z | weighted_derivative_sequence a x ∘ some = c}.Finite := by
  choose p p1 p2 using fun i => h.int (bilinear_indexed_matrix Y 1 z (X i))
  refine (Set.Finite.pi' fun i => Polynomial.finite_setOfPred_isRoot ((p1 i).map (eval c)).ne_zero).subset ?_
  rintro x ⟨hx, rfl⟩ i
  obtain ⟨χ, hχ⟩ := field_range_le_of_ratios_generate hx
  have := congrArg χ (p2 i)
  rw [Polynomial.hom_eval₂, map_zero, hχ, eval_X, show χ.comp _ = eval (weighted_derivative_sequence a x ∘ some) from RingHom.ext (eval_substitution_eq_weighted_eval hχ a)] at this
  exact (Polynomial.eval_map _ _).trans this
theorem coordinate_linear_map_2.exists_bounded_local_ideal_expansion {a : Option τ × κ → ℂ} (h : coordinate_linear_map_2 Y z a) (x : κ → ℂ) (hx : x ∈ hypersurface_coefficient_family Y 1 z) (h0 : weighted_derivative_sequence a x = 0) : x = 0 := by
  by_contra hn
  exact (h.exi_113 0).not_infinite (Set.infinite_of_injective_forall_mem (smul_left_injective ℂ hn)
    fun t => ⟨local_parameter_nsmul_1 x hx t, by rw [weighted_derivative_sequence_smul_1, h0, smul_zero]; rfl⟩)

def weighted_coloring_bound (a : Option τ × κ → ℂ) (b : κ → ℂ) : Option τ × κ → ℂ := fun p => p.1.elim (b p.2) fun j => a (some j, p.2)
omit [Fintype κ] in
theorem weighted_coloring_self (a : Option τ × κ → ℂ) : weighted_coloring_bound a (fun i => a (none, i)) = a := by
  funext ⟨o, i⟩; cases o <;> rfl
theorem differentiable_weighted_coloring [Fintype τ] (a : Option τ × κ → ℂ) : Differentiable ℂ (weighted_coloring_bound a) := by
  refine differentiable_pi.2 fun ⟨o, i⟩ => ?_
  cases o
  exacts [differentiable_apply i, differentiable_const _]
theorem exists_relation_of_continuous_functional [Fintype τ] [DecidableEq τ] [Nontrivial (BoundedProductRing Y 1 z)] (ℓ : (Option τ × κ → ℂ) → ℂ) (c : Continuous ℓ) (h : ∀ a, ℓ a ≠ 0 →
    ∃ F : MvPolynomial _ ℂ, F.IsHomogeneous d ∧ eval (Pi.single none 1) F ≠ 0 ∧ CanonicalAnticommutationRelations Y z a F) (a) (ha : ℓ a ≠ 0) : coordinate_linear_map_2 Y z a := by
  classical
  intro T hT hs
  have h1 : ∀ b, ℓ (weighted_coloring_bound a b) ≠ 0 → bilinear_indexed_matrix Y 1 z (L (weighted_coloring_bound a b) none) ∈ T := fun b hb => by
    obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := h _ hb
    refine tendsto_of_flat_valuation_transfer f1 _ f2 T hT (fun o => o.elim 0 (sum_mul_map_sub_sum Y z a)) (fun o => by cases o; exacts [T.zero_mem, hs _]) _ ?_
    refine Eq.trans ?_ ((comp_aeval_apply _ _ F).symm.trans (exists_annihilating_coefficient_matrix.2 map_ring_bifiltration_exp_mul_exp))
    refine congrArg (aeval · F) (funext fun o => ?_)
    cases o
    · simp
    · simp; rfl
  refine gen T fun i => ?_
  let b : κ → ℂ := fun i => a (none, i)
  have hb : ℓ (weighted_coloring_bound a b) ≠ 0 := by rwa [weighted_coloring_self]
  have h2 : Continuous fun t : ℂ => ℓ (weighted_coloring_bound a (b + t • Pi.single i 1)) := c.comp ((differentiable_weighted_coloring a).continuous.comp (by fun_prop))
  obtain ⟨t, t1, t0⟩ := (((h2.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using hb)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
  refine mem_of_smul_mem_of_ne_zero T t0 ?_
  convert T.sub_mem (h1 _ t1) (h1 _ hb) using 1
  rw [← map_sub, ← map_smul]
  congr 1
  simp [L, weighted_coloring_bound, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite C, smul_eq_C_mul]

variable (Y z) in
def Loc (x₀ : κ → ℂ) (a : Option τ × κ → ℂ) : Prop := map (weighted_derivative_sequence a · ∘ some) (𝓝[hypersurface_coefficient_family Y 1 z] x₀) = 𝓝 (weighted_derivative_sequence a x₀ ∘ some) ∧
  ∃ Ψ : (τ → ℂ) → κ → ℂ, ∀ᶠ x in 𝓝[hypersurface_coefficient_family Y 1 z] x₀, Ψ (weighted_derivative_sequence a x ∘ some) = x
theorem exists_column_choice_for_det_product [Fintype τ] {Φ : (τ → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0) (h2 : Function.Injective (fderiv ℂ Φ 0))
    (h3 : map Φ (𝓝 0) = 𝓝[hypersurface_coefficient_family Y 1 z] (Φ 0)) {p : (Option τ × κ → ℂ) → ℂ} (hp : InseparableResidueComparison d p) {a} (ha : p a ≠ 0) :
    ∃ a, p a ≠ 0 ∧ Loc Y z (Φ 0) a := by
  classical
  have hs := h1.hasStrictFDerivAt
  generalize fderiv ℂ Φ 0 = D at h2 hs
  obtain ⟨g, hg⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h2)
  let M : (Option τ × κ → ℂ) → Matrix τ κ ℂ := fun a => of fun j i => a (some j, i)
  have scaled_observable_family : Continuous M := continuous_matrix fun j i => continuous_apply _
  obtain ⟨a, a1, a2⟩ := hp.both (y := fun q => q.1.elim 0 fun j => LinearMap.toMatrix' g j q.2) ha
    (scaled_observable_family.matrix_mul (continuous_const (y := LinearMap.toMatrix' D.toLinearMap))).matrix_det (by
      show (LinearMap.toMatrix' g * LinearMap.toMatrix' D.toLinearMap).det ≠ 0
      rw [← LinearMap.toMatrix'_comp, hg]
      simp)
  let S := LinearMap.toContinuousLinearMap (M a).mulVecLin
  let e := (LinearEquiv.ofInjectiveEndo (S.comp D).toLinearMap ((injective_iff_map_eq_zero _).2 fun t ht =>
    Matrix.eq_zero_of_mulVec_eq_zero a2 (by rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact ht))).toContinuousLinearEquiv
  have h4 : HasStrictFDerivAt (fun t => S (Φ t)) (e : (τ → ℂ) →L[ℂ] τ → ℂ) 0 := S.hasStrictFDerivAt.comp 0 hs
  refine ⟨a, a1, ?_, Φ ∘ h4.localInverse _ _ _, ?_⟩
  · rw [← h3]
    exact h4.map_nhds_eq_of_equiv
  · rw [← h3, eventually_map]
    exact h4.eventually_left_inverse.mono fun t ht => congrArg Φ ht
theorem Loc.dehomogenized_polynomial_vanishing [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) (F : MvPolynomial τ ℂ) (fixed_subfield : F ≠ 0) :
    ∃ᶠ x in 𝓝[hypersurface_coefficient_family Y 1 z] x₀, eval (weighted_derivative_sequence a x ∘ some) F ≠ 0 := by
  obtain ⟨h1, c, hc⟩ := eval_comparison_and_exists_ne_zero F fixed_subfield
  have := h1.eventual_galois_of_transcendence_basis hc (weighted_derivative_sequence a x₀ ∘ some)
  rw [← h.1] at this
  exact this
theorem Loc.algebraic_independent_of_adjoin_eq_top [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) : AlgebraicIndependent ℂ (sum_mul_map_sub_sum Y z a) := by
  refine algebraicIndependent_iff.2 fun F hF => by_contra fun fixed_subfield => ?_
  obtain ⟨x, x1, hx⟩ := ((h.dehomogenized_polynomial_vanishing F fixed_subfield).and_eventually self_mem_nhdsWithin).exists
  obtain ⟨χ, hχ⟩ := field_range_le_of_ratios_generate hx
  exact x1 (by rw [← eval_substitution_eq_weighted_eval hχ, hF, map_zero])

theorem extend_one_1 : (exists_nonarchimedean_approximation 1 : Option τ → ℕ) = 1 := by
  funext o; cases o <;> rfl
theorem exists_integral_polynomial_simple_root {e Δ : ℕ} [IsDomain (BoundedProductRing Y 1 z)] (hd : PolynomialGrowthFiltration Y 1 z e Δ) {x₀ : κ → ℂ} {a : Option (Fin (e + 1)) × κ → ℂ}
    (nn : coordinate_linear_map_2 Y z a) (h : Loc Y z x₀ a) (hu : ∀ x ∈ hypersurface_coefficient_family Y 1 z, weighted_derivative_sequence a x = weighted_derivative_sequence a x₀ → x = x₀) : ∃ n ≤ Δ * (e + 1) ^ e,
      ∃ H : MvPolynomial _ ℂ, H.IsHomogeneous n ∧ CanonicalAnticommutationRelations Y z a H ∧ eval (weighted_derivative_sequence a x₀) (pderiv none H) ≠ 0 := by
  obtain ⟨-, n, n1, H, local_congruence_of_intertwining, exists_monic_division_degree_bound⟩ := exists_map_of_cone_preserving hd _ h.algebraic_independent_of_adjoin_eq_top 1 (L a) (fun o => by rw [extend_one_1]; exact linear_form_is_homogeneous_3 a o) nn
  have partial_derivative_relations := exists_annihilating_coefficient_matrix.1 ((exists_monic_division_degree_bound H).2 dvd_rfl)
  refine ⟨n, n1, H, by simpa only [extend_one_1, mul_one, IsHomogeneous] using local_congruence_of_intertwining.hom, partial_derivative_relations, fun h0 => ?_⟩
  have wei_121 : bilinear_indexed_matrix Y 1 z (aeval (L a) (pderiv none H)) ≠ 0 := fun e0 => by
    have h1 := map_dvd (optionEquivLeft ℂ _) ((exists_monic_division_degree_bound _).1 e0)
    have h2 := (local_congruence_of_intertwining.deg ▸ local_congruence_of_intertwining.pos).ne'
    rw [option_equiv_left_pderiv_none] at h1
    exact h2 (Polynomial.derivative_eq_zero.1
      (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  obtain ⟨F, fixed_subfield, b, hb⟩ : ∃ F ≠ 0, bilinear_indexed_matrix Y 1 z (aeval (L a) (pderiv none H)) ∣ aeval (sum_mul_map_sub_sum Y z a) F := by
    let _ := (aeval (sum_mul_map_sub_sum Y z a) : MvPolynomial _ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
    exact (IsIntegral.isAlgebraic (nn.int _)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero wei_121)
  obtain ⟨Ψ, hΨ⟩ := h.2
  obtain ⟨η, n0, hη⟩ := coefficient_property_of_finite_expansion hypersurface_subset_closure local_parameter_nsmul_1 (weighted_derivative_sequence a) (continuous_weighted_derivative_sequence a) (weighted_derivative_sequence_smul_1 a) nn.exists_bounded_local_ideal_expansion hu hΨ
  have c1 : ∀ᶠ x in 𝓝 x₀, dist (weighted_derivative_sequence a x) (weighted_derivative_sequence a x₀) < η / 2 := Metric.tendsto_nhds.1 (continuous_weighted_derivative_sequence a).continuousAt _ (half_pos n0)
  have c2 : ∀ᶠ x in 𝓝 x₀, dist (eval (weighted_derivative_sequence a x) (pderiv none H)) (eval (weighted_derivative_sequence a x₀) (pderiv none H)) < (η / 2) ^ (n - 1) :=
    Metric.tendsto_nhds.1 ((continuous_eval _).comp (continuous_weighted_derivative_sequence a)).continuousAt _ (by positivity)
  obtain ⟨x, x1, hx, deformed_anticommutator, cubic_parameter_bound⟩ := ((h.dehomogenized_polynomial_vanishing F fixed_subfield).and_eventually (Eventually.and self_mem_nhdsWithin
    ((c1.and c2).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨χ, hχ⟩ := field_range_le_of_ratios_generate hx
  rw [← eval_substitution_eq_weighted_eval hχ, hb, map_mul, hχ, eval_aeval_eq_eval_weighted_derivative_sequence, ← eval_specialization_eq_eval_1, specialize_pderiv_eq_derivative] at x1
  rw [h0, dist_zero_right, ← eval_specialization_eq_eval_1, specialize_pderiv_eq_derivative] at cubic_parameter_bound
  refine absurd (aev_100 _ (local_congruence_of_intertwining.mon.map _) _ ((eval_specialization_eq_eval_1 H _).trans (partial_derivative_relations x hx)) (left_ne_zero_of_mul x1) (η / 2) (half_pos n0).le
    fun r r1 r2 => not_lt.1 fun add_le_mul_add_div => r2 ?_) (by rw [local_congruence_of_intertwining.mon.natDegree_map, local_congruence_of_intertwining.deg]; exact cubic_parameter_bound.not_ge)
  obtain ⟨v, wed_100, v1⟩ := up (L a) (fun T hT hs => nn T hT fun j => hs _) (fun o => o.elim r (weighted_derivative_sequence a x ∘ some)) fun F hF => by
    obtain ⟨c, rfl⟩ := (exists_monic_division_degree_bound F).1 hF
    rw [map_mul, ← eval_specialization_eq_eval_1]
    exact mul_eq_zero_of_left r1 _
  simp only [eval_linear_form_1] at v1
  have v2 : dist (weighted_derivative_sequence a v) (weighted_derivative_sequence a x) < η / 2 := (dist_pi_lt_iff (half_pos n0)).2 fun o => by
    rw [v1]
    cases o
    · rw [dist_comm, dist_eq_norm]; exact add_le_mul_add_div
    · simpa using n0
  have v3 : Ψ (weighted_derivative_sequence a v ∘ some) = v := hη v wed_100 (by linarith [dist_triangle (weighted_derivative_sequence a v) (weighted_derivative_sequence a x) (weighted_derivative_sequence a x₀)])
  have le_mul_pow_succ_of_div_le : Ψ (weighted_derivative_sequence a x ∘ some) = x := hη x hx (by linarith)
  rw [show weighted_derivative_sequence a v ∘ some = weighted_derivative_sequence a x ∘ some from funext fun j => v1 (some j), le_mul_pow_succ_of_div_le] at v3
  rw [v3]
  exact (v1 none).symm

end finite_scale_index.polynomial_differentiation_condition_1.field_predicate
