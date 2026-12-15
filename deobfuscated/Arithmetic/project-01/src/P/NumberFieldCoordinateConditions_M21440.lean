import P.DisjointAverageNormDistBounds_M20993

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Complex
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
open ComplexOperatorData
namespace block_matrix_data
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {J : ℕ → S →L[ℂ] S} {X Y : Module.End ℂ S} {P : ComplexOperatorData S} {u : Completion S}
def Num_100 (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) ∧ ∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖
theorem Num_100.add (a : Num_100 J X) (b : Num_100 J Y) : Num_100 J (X + Y) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    obtain ⟨C', q⟩ := b.1 k
    exact ⟨C + C', fun u => by rw [LinearMap.add_apply, add_mul]; exact (norm_add_le _ _).trans (add_le_add (p u) (q u))⟩
  · obtain ⟨C, p⟩ := a.2
    obtain ⟨C', q⟩ := b.2
    refine ⟨C + C', fun k u => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p k u) (q k u))
theorem Num_100.smul (a : Num_100 J X) (c : ℂ) : Num_100 J (c • X) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    exact ⟨‖c‖ * C, fun u => by rw [LinearMap.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p u) (norm_nonneg c)⟩
  · obtain ⟨C, p⟩ := a.2
    exact ⟨‖c‖ * C, fun k u => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p k u) (norm_nonneg c)⟩
theorem Num_100.ideal_morphism_transport (a : Num_100 J X) (e : ∀ u, X u = Y u) : Num_100 J Y := (LinearMap.ext e : X = Y) ▸ a
def G (P : ComplexOperatorData S) (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := ∀ a ∈ P.hypersurface_bound_of_jacobian, ∀ b ∈ P.hypersurface_bound_of_jacobian, Num_100 J (zpow_mul_mem_padic_int_iff a * X * zpow_mul_mem_padic_int_iff b)
theorem G.add (p : G P J X) (q : G P J Y) : G P J (X + Y) := fun a ha b hb => by rw [mul_add, add_mul]; exact (p a ha b hb).add (q a ha b hb)
theorem G.smul (p : G P J X) (c : ℂ) : G P J (c • X) := fun a ha b hb => by rw [mul_smul_comm, smul_mul_assoc]; exact (p a ha b hb).smul c
theorem G.exi_106 (p : G P J X) : G P J (-X) := neg_one_smul ℂ X ▸ p.smul (-1)
theorem G.fg_adjoin_and_is_transcendence_basis (p : G P J X) (q : G P J Y) : G P J (X - Y) := by rw [sub_eq_add_neg]; exact p.add q.exi_106
theorem G.matrix_evaluations_eq_on_domain (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.hypersurface_bound_of_jacobian) : G P J (zpow_mul_mem_padic_int_iff c * X) := fun a ha b hb => (p (a * c) (mul_mem ha hc) b hb).ideal_morphism_transport fun _ => rfl
theorem G.r (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.hypersurface_bound_of_jacobian) : G P J (X * zpow_mul_mem_padic_int_iff c) := fun a ha b hb => (p a ha (c * b) (mul_mem hc hb)).ideal_morphism_transport fun _ => rfl
theorem G.lie_word_functional_of_index_bounds (p : G P J X) : Num_100 J X := (p 1 (one_mem _) 1 (one_mem _)).ideal_morphism_transport fun _ => rfl
theorem exists_uniform_lattice_bound_1 (C : ℝ) (b : S →L[ℂ] S) (u : S) : C * ‖b u‖ ≤ |C| * ‖b‖ * ‖u‖ := by
  rw [mul_assoc]; exact mul_le_mul (le_abs_self C) (b.le_opNorm u) (norm_nonneg _) (abs_nonneg C)
theorem exists_dual_coordinate_expansion (σ c a J : S →L[ℂ] S) (d : Module.End ℂ S) (C : ℝ) (hσ : ∀ u v, ⟪σ u, σ v⟫_ℂ = ⟪u, v⟫_ℂ) (ha : ∀ w z, ⟪w, σ (a z)⟫_ℂ = ⟪c w, σ z⟫_ℂ)
    (blo_104 : ∀ u v, ⟪J u, σ v⟫_ℂ = ⟪u, σ (J v)⟫_ℂ) (hd : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) (h : ∀ u, ‖d (c (J u) - J (c u))‖ ≤ C * ‖u‖) (v : S) :
    ‖a (J (d v)) - J (a (d v))‖ ≤ C * ‖v‖ := by
  have hlo_116 : ∀ u, ‖σ u‖ = ‖u‖ := fun u => by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hσ, ← norm_eq_sqrt_re_inner]
  have e : ∀ w, ⟪w, σ (a (J (d v)) - J (a (d v)))⟫_ℂ = ⟪d (c (J w) - J (c w)), σ v⟫_ℂ := fun w => by
    rw [map_sub σ, inner_sub_right, ha w, ← blo_104 (c w), ← blo_104 w, ha (J w), map_sub d, inner_sub_left, hd, hd]; ring
  generalize a (J (d v)) - J (a (d v)) = z at e
  have h1 : ‖z‖ * ‖z‖ ≤ ‖z‖ * (C * ‖v‖) := calc
    ‖z‖ * ‖z‖ = ‖⟪σ z, σ z⟫_ℂ‖ := by rw [hσ, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    _ ≤ ‖d (c (J (σ z)) - J (c (σ z)))‖ * ‖σ v‖ := by rw [e]; exact norm_inner_le_norm _ _
    _ ≤ C * ‖σ z‖ * ‖σ v‖ := mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
    _ = _ := by rw [hlo_116, hlo_116]; ring
  rcases (norm_nonneg z).eq_or_lt with z0 | z0
  · exact z0.symm.trans_le ((norm_nonneg _).trans (h v))
  · exact le_of_mul_le_mul_left h1 z0
theorem g_of_lefschetz_and_symmetric_operators (A : P.CommutingLefschetzData) (M : P.BoundedSymmetricOperators J) (hσ : ∀ u v, ⟪P.σ u, v⟫_ℂ = ⟪u, P.σ v⟫_ℂ) (permutation_involutive : ∀ u, P.σ (P.σ u) = u) (h_arg_7422 : P.σ ∈ P.hypersurface_bound_of_jacobian) (adj : ∀ y ∈ P.hypersurface_bound_of_jacobian, ∃ y' ∈ P.hypersurface_bound_of_jacobian, SplitLieQuotient (zpow_mul_mem_padic_int_iff y) (zpow_mul_mem_padic_int_iff y')) : G P J P.d := by
  intro a ha b hb
  obtain ⟨a', ha', directional_valuation_bounds⟩ := adj a ha
  obtain ⟨C1, h1⟩ := M.comm b hb
  obtain ⟨card_common_zeros_le_of_not_dvd, h2⟩ := M.exists_commutator_bound
  obtain ⟨vanishing_of_many_curve_points_2, h3⟩ := M.comm (P.σ * a' * P.σ) (mul_mem (mul_mem h_arg_7422 ha') h_arg_7422)
  have h_loc_20875 : ∀ u v, ⟪P.σ u, P.σ v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by rw [hσ, permutation_involutive]
  refine ⟨fun k => ?_, ‖a‖ * (C1 + |card_common_zeros_le_of_not_dvd| * ‖b‖) + |vanishing_of_many_curve_points_2| * ‖b‖, fun k u => ?_⟩
  · obtain ⟨exists_small_kernel_vector_3, h4⟩ := M.smooth k
    refine ⟨‖a‖ * (C1 + |exists_small_kernel_vector_3| * ‖b‖), fun u => ?_⟩
    have e : P.d (b (J k u)) = P.d (b (J k u) - J k (b u)) + P.d (J k (b u)) := by rw [map_sub, sub_add_cancel]
    calc ‖a (P.d (b (J k u)))‖ ≤ ‖a‖ * ‖P.d (b (J k u))‖ := a.le_opNorm _
      _ ≤ ‖a‖ * (C1 * ‖u‖ + |exists_small_kernel_vector_3| * ‖b‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h4 _).trans (exists_uniform_lattice_bound_1 _ _ _))))) (norm_nonneg _)
      _ = _ := by ring
  · have e : a (P.d (b (J k u))) - J k (a (P.d (b u))) = a (P.d (b (J k u) - J k (b u)) + (P.d (J k (b u)) - J k (P.d (b u)))) + (a (J k (P.d (b u))) - J k (a (P.d (b u)))) := by
      simp only [map_add, map_sub]; abel
    have h5 := exists_dual_coordinate_expansion P.σ (P.σ * a' * P.σ) a (J k) P.d vanishing_of_many_curve_points_2 h_loc_20875 (fun w z => (hσ w _).symm.trans ((directional_valuation_bounds.symm _ _).symm.trans (h_loc_20875 _ _).symm)) (M.symm k) A.d_skew_adjoint (h3 k) (b u)
    calc ‖a (P.d (b (J k u))) - J k (a (P.d (b u)))‖ ≤ ‖a‖ * (C1 * ‖u‖ + |card_common_zeros_le_of_not_dvd| * ‖b‖ * ‖u‖) + |vanishing_of_many_curve_points_2| * ‖b‖ * ‖u‖ := (congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add
          ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h2 k _).trans (exists_uniform_lattice_bound_1 _ _ _)))) (norm_nonneg _))) (h5.trans (exists_uniform_lattice_bound_1 _ _ _))))
      _ = _ := by ring
theorem tendsto_inner_completion_zero (M : P.BoundedSymmetricOperators J) (exists_continuous_polynomial_divided_difference : SplitLieQuotient P.d P.d') (s s' : S) : Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨δ, h_arg_11404, h_loc_8447⟩ : ∃ δ > 0, δ * (‖P.d' s'‖ * ‖s‖ + ‖s'‖ * ‖P.d s‖ + ‖s'‖ * ‖s‖ + 1) = ε := ⟨ε / _, div_pos hε (by positivity), div_mul_cancel₀ ε (by positivity)⟩
  refine (M.homotopy δ h_arg_11404).mono fun k ⟨A, R, hA, hR, e⟩ => ?_
  have h : ∀ (B : S →L[ℂ] S) (v w : S), ‖B‖ ≤ δ → ‖⟪v, B w⟫_ℂ‖ ≤ ‖v‖ * (δ * ‖w‖) := fun B v w hB =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB w) (norm_nonneg _))
  rw [dist_eq_norm, ← inner_sub_right, e, inner_add_right, inner_add_right, ← exists_continuous_polynomial_divided_difference.symm s' (A s)]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h _ _ _ hA) (h _ _ _ hA))) (h _ _ _ hR))).trans_lt ?_
  nlinarith
theorem coordinate_eq_zero_of_single_mem_span {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : SplitLieQuotient X Y) (hY : Tendsto (fun j => Y (s j)) atTop (𝓝 0)) : tensor_subspace_condition X u := fun v =>
  tendsto_nhds_unique ((tendsto_const_nhds (x := ((X v : S) : Completion S))).inner (𝕜 := ℂ) hs) (by
    simp only [Completion.inner_coe, h v]
    simpa only [inner_zero_right] using (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hY)
theorem zero_free_polydisc_add (p : tensor_subspace_condition X u) (q : tensor_subspace_condition Y u) : tensor_subspace_condition (X + Y) u := fun s => by rw [LinearMap.add_apply, Completion.coe_add, inner_add_left, p s, q s, add_zero]
theorem split_lie_quotient_add_1 {X' Y' : Module.End ℂ S} (p : SplitLieQuotient X X') (q : SplitLieQuotient Y Y') : SplitLieQuotient (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, p, q]
theorem dependent_sum_of_card_le (p : SplitLieQuotient X Y) : SplitLieQuotient (X + Y) (X + Y) := by
  have := split_lie_quotient_add_1 p p.symm
  rwa [add_comm Y X] at this
theorem inner_completion_adjoint_1 {y y' : S →L[ℂ] S} (h : SplitLieQuotient (zpow_mul_mem_padic_int_iff y') (zpow_mul_mem_padic_int_iff y)) (w : S) (u : Completion S) : ⟪(w : Completion S), y.completion u⟫_ℂ = ⟪((y' w : S) : Completion S), u⟫_ℂ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_const.inner y.completion.continuous) (continuous_const.inner continuous_id)
  | ih a => simpa using (h w a).symm
theorem completion_limit_of_lie_relations {y y' : S →L[ℂ] S} {Z Z' : Module.End ℂ S} {c c' : ℂ} {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : SplitLieQuotient X Y) (hy : SplitLieQuotient (zpow_mul_mem_padic_int_iff y') (zpow_mul_mem_padic_int_iff y))
    (e : zpow_mul_mem_padic_int_iff y * X - X * zpow_mul_mem_padic_int_iff y = c • Z) (e' : zpow_mul_mem_padic_int_iff y' * X - X * zpow_mul_mem_padic_int_iff y' = c' • Z') (tX : Tendsto (fun j => X (s j)) atTop (𝓝 0)) (maps_to_sup : Tendsto (fun j => Z (s j)) atTop (𝓝 0))
    (elimination_ideal : tensor_subspace_condition X u) (h_lt_1165 : tensor_subspace_condition Z' u) : tensor_subspace_condition (X + Y) (y.completion u) := by
  refine zero_free_polydisc_add (fun v => ?_) (coordinate_eq_zero_of_single_mem_span (s := fun j => y (s j)) (by simpa [Function.comp_def] using (y.completion.continuous.tendsto u).comp hs) h.symm ?_)
  · have : y' (X v) = X (y' v) + c' • Z' v := eq_add_of_sub_eq' (LinearMap.congr_fun e' v)
    rw [inner_completion_adjoint_1 hy, this, Completion.coe_add, Completion.coe_smul, inner_add_left, inner_smul_left, elimination_ideal, h_lt_1165, mul_zero, add_zero]
  · have : ∀ v, X (y v) = y (X v) - c • Z v := fun v => eq_sub_of_add_eq (eq_add_of_sub_eq' (LinearMap.congr_fun e v)).symm
    simp only [this]
    simpa [Function.comp_def] using ((y.continuous.tendsto 0).comp tX).sub (maps_to_sup.const_smul c)
theorem coeff_mul_sub_extremes_mem (y z : S →L[ℂ] S) (u : Completion S) : (y * z).completion u = y.completion (z.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y * z).completion.continuous (y.completion.continuous.comp z.completion.continuous)
  | ih a => simp
theorem add_residue_representatives (y z : S →L[ℂ] S) (u : Completion S) : (y + z).completion u = y.completion u + z.completion u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y + z).completion.continuous (y.completion.continuous.add z.completion.continuous)
  | ih a => simp [Completion.coe_add]
theorem completion_scalar_apply (c : ℂ) (u : Completion S) : (algebraMap ℂ (S →L[ℂ] S) c).completion u = c • u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (algebraMap ℂ (S →L[ℂ] S) c).completion.continuous (continuous_const_smul c)
  | ih a => simp [Completion.coe_smul]
end block_matrix_data
open block_matrix_data
theorem continuous_matrix_of_norm_group : continuous_matrix_condition_1 → two_point_test_of_tensor_subspace → matrix_continuity_condition := by
  intro K F S _ _ P ⟨A, J, M⟩
  obtain ⟨mem_level_three_of_related, exists_valuation_witnesses, h_loc_8633, hσ, permutation_involutive, h_arg_7422, -, -, ScaleDominates, -, -, -, ArithmeticCompatibility, h_le_824, -, adj, nm⟩ := K S P A
  have h_loc_10695 : ∀ u, P.σ (P.σ u) = u := fun u => DFunLike.congr_fun permutation_involutive u
  have g := g_of_lefschetz_and_symmetric_operators A M hσ h_loc_10695 h_arg_7422 adj
  have index_mem : P.N ∈ P.hypersurface_bound_of_jacobian := Algebra.subset_adjoin (by simp)
  have gc : G P J P.bounded_polynomial_projection := (g.matrix_evaluations_eq_on_domain index_mem).fg_adjoin_and_is_transcendence_basis (g.r index_mem)
  have g1 : G P J P.exists_real_invertible_intertwiner := (g.add gc).smul _
  have g2 : G P J P.disjoint_average_norm_dist_bounds := (g.fg_adjoin_and_is_transcendence_basis gc).smul _
  have lift_compatibility_of_intertwining : G P J P.complex_linear_endomorphism := ((g2.matrix_evaluations_eq_on_domain h_arg_7422).r h_arg_7422).exi_106
  have level_subgroup_of_matrix_and_polynomial : G P J P.complex_endomorphism := ((g1.matrix_evaluations_eq_on_domain h_arg_7422).r h_arg_7422).exi_106
  have polynomial_bound_of_joint_filtration : G P J P.d' := ((g.matrix_evaluations_eq_on_domain h_arg_7422).r h_arg_7422).exi_106
  have exists_continuous_polynomial_divided_difference : SplitLieQuotient P.d P.d' := by rw [h_loc_8633]; exact (congrArg (SplitLieQuotient · _) exists_valuation_witnesses).mpr (split_lie_quotient_add_1 mem_level_three_of_related.split_lie_quotient mem_level_three_of_related.adj)
  have le : ∀ {a b : S}, ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 → ‖a‖ ≤ ‖b‖ := fun h => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have st : ∀ X Y : Module.End ℂ S, SplitLieQuotient X Y → G P J X → G P J Y → (∀ v, ‖(P.disjoint_average_norm_dist_bounds + P.complex_endomorphism) v‖ ≤ ‖(X + Y) v‖) → ∀ u, tensor_subspace_condition (X + Y) u → P.completion_point_condition u := fun X Y a p q l u h => by
    obtain ⟨s, hs, t⟩ := F S (X + Y) J (fun k => P.σ * J k * P.σ) (dependent_sum_of_card_le a) (fun k u v => (congrArg (fun w => ⟪J k u, w⟫_ℂ) (h_loc_10695 v)).symm.trans (M.symm k u (P.σ v))) M.bdd (tendsto_inner_completion_zero M exists_continuous_polynomial_divided_difference)
      (p.add q).lie_word_functional_of_index_bounds.1 (p.add q).lie_word_functional_of_index_bounds.2 u h
    have t' : Tendsto (fun j => ‖(X + Y) (s j)‖) atTop (𝓝 0) := by simpa only [Completion.norm_coe, norm_zero] using t.norm
    refine ⟨s, hs, fun Z int_109 => squeeze_zero_norm (fun j => le_trans ?_ (l _)) t'⟩
    obtain ⟨-, n1, power_growth_estimate_of_le_pow, -, polynomial_bound_by_sixth_power⟩ := nm (s j)
    rw [polynomial_bound_by_sixth_power] at power_growth_estimate_of_le_pow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at int_109
    rcases int_109 with rfl | rfl | rfl | rfl
    · exact le (power_growth_estimate_of_le_pow.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (power_growth_estimate_of_le_pow.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
  have four : ∀ u, P.completion_point_condition u → tensor_subspace_condition P.exists_real_invertible_intertwiner u ∧ tensor_subspace_condition P.disjoint_average_norm_dist_bounds u ∧ tensor_subspace_condition P.complex_linear_endomorphism u ∧ tensor_subspace_condition P.complex_endomorphism u := fun u ⟨s, hs, t⟩ =>
    ⟨coordinate_eq_zero_of_single_mem_span hs mem_level_three_of_related.split_lie_quotient (t _ (by simp)), coordinate_eq_zero_of_single_mem_span hs mem_level_three_of_related.adj (t _ (by simp)), coordinate_eq_zero_of_single_mem_span hs mem_level_three_of_related.split_lie_quotient.symm (t _ (by simp)), coordinate_eq_zero_of_single_mem_span hs mem_level_three_of_related.adj.symm (t _ (by simp))⟩
  have s1 := st _ _ exists_continuous_polynomial_divided_difference g polynomial_bound_of_joint_filtration fun v => le (by rw [(nm v).2.2.2.1]; nlinarith [sq_nonneg ‖(P.disjoint_average_norm_dist_bounds + P.complex_endomorphism) v‖])
  have s2 := st _ _ mem_level_three_of_related.adj g2 level_subgroup_of_matrix_and_polynomial fun v => le_rfl
  have mul_vec_eq_zero_of_det_ne_zero := st _ _ mem_level_three_of_related.split_lie_quotient g1 lift_compatibility_of_intertwining fun v => (nm v).2.2.2.2.ge
  have hs : ∀ u, u ∈ P.completion_submodule ↔ P.completion_point_condition u := fun u => ⟨fun h => s1 u (zero_free_polydisc_add h.1 h.2), fun h => by
    obtain ⟨a, b, c, d⟩ := four u h
    exact ⟨(congrArg (tensor_subspace_condition · u) exists_valuation_witnesses).mpr (zero_free_polydisc_add a b), (congrArg (tensor_subspace_condition · u) h_loc_8633).mpr (zero_free_polydisc_add c d)⟩⟩
  refine ⟨fun u => ⟨hs u, (hs u).trans ⟨fun h => zero_free_polydisc_add (four u h).2.1 (four u h).2.2.2, s2 u⟩, (hs u).trans ⟨fun h => zero_free_polydisc_add (four u h).1 (four u h).2.2.1, mul_vec_eq_zero_of_det_ne_zero u⟩,
    fun h => zero_free_polydisc_add h.1 h.2, fun h => (hs u).2 (s1 u h)⟩, fun y hy => ?_⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    intro u hu
    obtain ⟨-, b, c, -⟩ := four u ((hs u).1 hu)
    obtain ⟨s, residue_approximation_of_discrete_norm, t⟩ := (hs u).1 hu
    have h_loc_19327 : zpow_mul_mem_padic_int_iff P.L * P.disjoint_average_norm_dist_bounds - P.disjoint_average_norm_dist_bounds * zpow_mul_mem_padic_int_iff P.L = (0 : ℂ) • P.disjoint_average_norm_dist_bounds := by rw [zero_smul, ArithmeticCompatibility.eq, sub_self]
    have tb := t P.disjoint_average_norm_dist_bounds (by simp)
    refine (hs _).2 (s2 _ ?_)
    rcases hy with rfl | rfl | rfl
    · exact completion_limit_of_lie_relations residue_approximation_of_discrete_norm mem_level_three_of_related.adj A.normal_split_quotient ScaleDominates ScaleDominates tb tb b b
    · exact completion_limit_of_lie_relations residue_approximation_of_discrete_norm mem_level_three_of_related.adj A.lattice_split_quotient.symm h_loc_19327 h_le_824 tb tb b c
    · exact completion_limit_of_lie_relations residue_approximation_of_discrete_norm mem_level_three_of_related.adj A.lattice_split_quotient h_le_824 h_loc_19327 tb (t P.complex_linear_endomorphism (by simp)) b b
  | algebraMap c => exact fun u hu => by rw [completion_scalar_apply]; exact P.completion_submodule.smul_mem c hu
  | add y z _ _ p q => exact fun u hu => by rw [add_residue_representatives]; exact add_mem (p u hu) (q u hu)
  | mul y z _ _ p q => exact fun u hu => by rw [coeff_mul_sub_extremes_mem]; exact p _ (q u hu)
end ProjectiveVarieties_1.centralizes_rational_vector
