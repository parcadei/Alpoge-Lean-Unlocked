import P.IntegralValuationPresentation_M93984

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties_1.B

theorem matrix_condition_of_finite_coordinates : ArithmeticAtlasHypotheses → homogeneous_test_iterate_bound → valuation_space_condition_1 := by
  rintro o rel_index_eq_map_mul_ker k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J J' _ _ u u' θ ϑ ν e G H G' P P₂ t M
    h1 hs cont_diff_at_smul_fderiv_apply sf
  have eq : ∀ (φ : A →ₐ[k] ℂ) (j : ℕ) (v : Fin j → Fin p → ℂ), ‖coordinate_condition_iterate ϑ δ G' P₂ φ v‖ = ‖coordinate_condition_iterate ϑ δ G' P φ v‖ := fun φ j v => by
    obtain ⟨B₀, c₀, vector_submodule_of_matrix, hs'⟩ := o.finset_of_reduction k E p m A τ δ₀ δ y hb hr hδ
    have local_pair_relation : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    obtain ⟨Φ, sh, e0, -⟩ := hs' φ _ local_pair_relation fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
      Metric.mem_ball_self (by positivity)
    generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
    clear local_pair_relation
    generalize (fun i => φ (τ i)) = w at e0 mem
    subst e0
    have aev_100 := (o.polynomial_property_of_reduction k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
    have c2 := (o.subset_chains p k A J J' U Φ sh.1 sh.2.1).2
    have map_ring_bifiltration_exp_mul_exp := ((o.subset_chains p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' hs.top).2.2
    have embed_doubled_index : ∀ P, valuation_le_aeval_pow ϑ (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G') (fun w => CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) P) w v =
        coordinate_condition_iterate ϑ δ G' P (Φ w) v := fun P => congrArg _ (_root_.funext fun i => map_ring_bifiltration_exp_mul_exp p δ (v i) w (v i) fun x => aev_100 x _)
    rw [← embed_doubled_index, ← embed_doubled_index]
    refine cont_diff_at_smul_fderiv_apply p U _ _ _ (c2 _ _ G' P h1.base h1.top h1.patch) _ _ (c2 _ _ G' P₂ hs.base hs.top hs.patch)
      (fun y _ K _ ψ x on β β' a b z tendsto_padic_of_pow_dvd_sub => ?_) w mem j v
    have g := ((o.gen N' A J' G').2.2.2 ℂ (Φ y : A →+* ℂ)).1
    have s := ((o.sat N' A (gen G')).2.2.2.2.2.2 ℂ (Φ y : A →+* ℂ)).2.1 K ψ x
    rw [g] at on tendsto_padic_of_pow_dvd_sub
    rw [s.2 (s.1.1 on)] at tendsto_padic_of_pow_dvd_sub
    have := sf K _ x (s.1.1 on) β β' (by simpa only [CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, eval₂_map] using a) (by simpa only [CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, eval₂_map] using b) z tendsto_padic_of_pow_dvd_sub
    simpa only [CompatibleCoordinateModel.gram_form_eq_quadratic_of_sum, CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, pderiv_map, ← map_mul, ← map_sub, eval₂_map] using this
  obtain ⟨u₁, h⟩ := rel_index_eq_map_mul_ker N n d u u' J e
  obtain ⟨B, h⟩ := h k E p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' θ ϑ ν H G' P₂ hs
  simp only [eq] at h
  let z : Option (Option (Fin p) × Σ j, (H j).support) → A := fun o =>
    o.elim 1 fun w => w.1.elim ((H w.2.1).coeff w.2.2) fun i => ∑ c, M i c * δ c ((H w.2.1).coeff w.2.2)
  let ε := Fintype.equivFin (Option (Option (Fin p) × Σ j, (H j).support))
  refine ⟨_, fun β => z (ε.symm β) ^ (u₁ + 1), fun C hC β => pow_mem ?_ _, B ^ 2, fun φ j I => ?_⟩
  · obtain _ | ⟨_ | i, b, α⟩ := ε.symm β
    exacts [C.one_mem, (hC b α).1, (hC b α).2 i]
  obtain ⟨o, ho⟩ := Finite.exists_max fun o => ‖φ (z o)‖
  have r1 : 1 ≤ ‖φ (z o)‖ := le_trans (le_of_eq (by rw [show z none = 1 from rfl, map_one, norm_one])) (ho none)
  have := h φ t j (fun i c => φ (M (I i) c)) _ _ r1 (zero_lt_one.trans_le r1) fun b α => by
    by_cases w : α ∈ (H b).support
    · refine ⟨ho (some (none, ⟨b, α, w⟩)), fun i => le_trans (le_of_eq (congrArg _ ?_)) (ho (some (some (I i), ⟨b, α, w⟩)))⟩
      exact (Finset.sum_congr rfl fun c _ => (map_mul φ _ _).symm).trans (map_sum φ _ _).symm
    · simp only [notMem_support_iff.1 w, map_zero, mul_zero, Finset.sum_const_zero, norm_zero]
      exact ⟨norm_nonneg _, fun _ => norm_nonneg _⟩
  have le := Finset.single_le_sum (f := fun β => ‖φ (z (ε.symm β) ^ (u₁ + 1))‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (ε o))
  generalize ∑ β, ‖φ (z (ε.symm β) ^ (u₁ + 1))‖ ^ 2 = T at le ⊢
  rw [Equiv.symm_apply_apply, map_pow, norm_pow] at le
  rw [map_pow, norm_pow, ← pow_mul, mul_left_comm, mul_comm 2, pow_mul, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) this 2).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, mul_assoc B, ← pow_succ, mul_pow, mul_assoc (B ^ 2)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (le.trans
    (le_mul_of_one_le_left ((sq_nonneg _).trans le) (le_add_of_nonneg_right (sq_nonneg _)))) (sq_nonneg _)) j) (sq_nonneg _)

end ProjectiveVarieties_1.B
