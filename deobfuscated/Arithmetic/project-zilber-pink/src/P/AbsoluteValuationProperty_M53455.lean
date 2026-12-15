import P.ArithmeticAction_M68277

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicIntertwinerCompatibility.descends_to_subfield
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {S : LocalMatrixApproximation p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ}
theorem exists_common_theta_level (T : S.PadicIsometricAction ζ A) {N : Subgroup S.G} (n : N ∈ S.𝒪) (s : Finset S.Λ) : (∀ w ∈ s, w ∈ A) →
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ w ∈ s, S.ThetaLevelHypotheses N' w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨N, n, le_rfl, nofun⟩
  | insert w s _ ih =>
    intro h
    obtain ⟨N₁, n₁, l, q⟩ := ih fun w u => h w (mem_insert_of_mem u)
    obtain ⟨N₂, n₂, q'⟩ := (T.cont_diff_at_smul_fderiv_apply.2 w (h w (mem_insert_self _ _))).2
    obtain ⟨N₃, n₃, l'⟩ := (T.exists_spanning_field_generators N₁ n₁).2.2.1 N₂ n₂
    exact ⟨N₃, n₃, fun g u => l (l' u).1, forall_mem_insert _ _ _ |>.2 ⟨fun g u => q' g (l' u).2, fun w v g u => q w v g (l' u).1⟩⟩

theorem absolute_valuation_property : absolute_value_condition_36 := fun eta_100 p _ S ζ A _ T N n => by
  classical
  have exi_145 := den eta_100 T.odd
  obtain ⟨m, a, b, α, h1, h2, -⟩ := T.bas N n
  obtain ⟨N₀, n₀, z⟩ := T.exists_bounded_eliminant_of_invariant_family 2⁻¹ (by norm_num)
  obtain ⟨N₁, n₁, l₁⟩ := (T.exists_spanning_field_generators N n).2.2.1 N₀ n₀
  have ha := fun i => h1 (a i) (.inr ⟨i, .inl rfl⟩)
  have hb := fun i => h1 (b i) (.inr ⟨i, .inr rfl⟩)
  obtain ⟨N', n', l, q⟩ := exists_common_theta_level T n₁ (univ.image a ∪ univ.image b) fun w u => by
    rcases mem_union.1 u with u | u <;> obtain ⟨i, -, rfl⟩ := mem_image.1 u
    exacts [(ha i).1, (hb i).1]
  obtain ⟨_, t1, t2, matrix_submodule_bound_combined⟩ := exists_bounded_invariant_averaging T n
  refine ⟨N', n', fun g u => (l₁ (l u)).1, fun γ u z0 x f => ?_⟩
  have map_zeta_ratio_inv_action : ‖S.z γ‖ < 1 := (z γ (l₁ (l u)).2).trans_lt (by norm_num)
  have skew_adjoint_of_hermitian_contraction : ∀ i, S.a γ (a i) = a i := fun i => q _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))) γ u
  have rational_matrix_bound_of_similitude : ∀ i, S.a γ (b i) = b i := fun i => q _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))) γ u
  have e : x = ∑ i, a i * trdeg_of_independent_coordinate_polynomials N (b i * x) := by
    simp only [t1, mul_sum, map_mul, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, fun c : S.χ.ker ⧸ N.subgroupOf S.χ.ker => h2 _ c.out.2]
    have k : ∀ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, c.out.1 ∈ N ↔ ((1 : S.χ.ker) : _ ⧸ N.subgroupOf S.χ.ker) = c := fun c => by
      conv_rhs => rw [← c.out_eq', ← QuotientGroup.mk, QuotientGroup.eq, inv_one, one_mul]
      rfl
    simp only [k, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [quotient_representative_action_eq f]
    exact (determinant_equations_of_local_bounds x).symm
  have f' := fun i => matrix_submodule_bound_combined _ (theta_level_hypotheses_mul (hb i).2.1 f)
  refine ⟨?_, fun h => ?_, fun h g v w => exists_base_coordinates_of_galois_stable_line T exi_145 map_zeta_ratio_inv_action z0 (.inl n) (l₁ (l u)).1 f h v w⟩
  · choose c y c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds using fun i => prime_power_modulus_comparison T exi_145 map_zeta_ratio_inv_action z0 (f' i).1
    have k : ∀ c : Fin m → S.Λ, (∀ i, ‖c i‖ ≤ p ^ 3 * ‖trdeg_of_independent_coordinate_polynomials N (b i * x)‖) → ‖∑ i, a i * c i‖ ≤ p ^ 5 * ‖x‖ := fun c h =>
      nonarchimedean_sum_le_of_forall_le (by positivity) fun i => (norm_mul_le _ _).trans ((mul_le_mul (ha i).2.2 ((h i).trans (mul_le_mul_of_nonneg_left
        ((t2 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb i).2.2 (norm_nonneg _)))) (by positivity)))
        (norm_nonneg _) ad_sq_sub_two_i_smul_ad_eq_zero.le).trans_eq (by ring))
    refine ⟨_, _, fun g v => (map_sum _ _ _).trans (sum_congr rfl fun i _ => theta_level_hypotheses_mul (ha i).2.1 (fun g v => c1 i g v.2) g v),
      (map_sum _ _ _).trans (sum_congr rfl fun i _ => by rw [map_mul, skew_adjoint_of_hermitian_contraction, c2]), e.trans ?_, k c integer_ring_criterion_of_saturation, k y curve_point_bound_of_auxiliary_bounds⟩
    rw [map_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [curve_point_vanishing_of_fiber_hypotheses i, map_mul, skew_adjoint_of_hermitian_contraction]; ring
  · have g1 : S.ThetaLevelHypotheses (N ⊓ S.χ.ker) (S.a γ x - x) := fun g v => by
      rw [map_sub, f g v, ← valuation_matrix_aeval, show g * γ = γ * (γ⁻¹ * g * γ) by group, valuation_matrix_aeval,
        f _ ⟨(T.exists_spanning_field_generators N n).1.conj_mem' _ v.1 _, (MonoidHom.normal_ker _).conj_mem' _ v.2 _⟩]
    have k : ∀ i, S.a γ (trdeg_of_independent_coordinate_polynomials N (b i * x)) - trdeg_of_independent_coordinate_polynomials N (b i * x) = trdeg_of_independent_coordinate_polynomials N (b i * (S.a γ x - x)) := fun i => by
      rw [(f' i).2 γ (l₁ (l u)).1, map_mul, rational_matrix_bound_of_similitude, t1, t1, t1, ← sum_sub_distrib]
      simp only [mul_sub, map_sub]
    rw [e, map_sum]
    exact sum_congr rfl fun i _ => by
      rw [map_mul, skew_adjoint_of_hermitian_contraction, exists_auxiliary_scale T exi_145 map_zeta_ratio_inv_action z0 (f' i).1 (by rw [k, (matrix_submodule_bound_combined _ (theta_level_hypotheses_mul (hb i).2.1 g1)).2 γ (l₁ (l u)).1, map_mul, rational_matrix_bound_of_similitude, h])]

end finite_scale_index.PadicIntertwinerCompatibility.descends_to_subfield
