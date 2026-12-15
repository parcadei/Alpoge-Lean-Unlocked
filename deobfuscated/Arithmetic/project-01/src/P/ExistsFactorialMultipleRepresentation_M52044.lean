import P.EvalWeightedHomogeneousScale_M62457
import P.TorsionBound_M63091
import P.ExistsAuxiliaryOfOrbitApproximation_M12172

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple is_dependent_over_set Matrix

theorem ComplexTorusAction.exists_factorial_multiple_representation {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ComplexTorusAction g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.valuation_subrings_agree_at r) :
    ∃ p, X.LinearPeriodAction p (logarithmic_error_term t).factorial ∧
      ∀ y ∈ X.nor_100, ∃ a, (logarithmic_error_term t).factorial • y = (p a : auxiliary_index_type (Fin g)) := by
  unfold logarithmic_error_term
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.period_subgroup_2 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.period_subgroup_2 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.period_subgroup_2 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := finite_matrix_identity g (2 * (r * k)) X.Ω H
    {G | Wei_100 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.exi_130
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.weighted_frame_of_homogeneous_eval hF).eval_weighted_homogeneous_scale r₀).exists_derivative_of_vanishing X.exi_130 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show polynomial_level_bound g (2 * (r * k)) ^ 2 ≤
      polynomial_level_bound t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold polynomial_level_bound
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (polynomial_level_bound t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (polynomial_level_bound t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.polynomial_index_subgroup) : a ∈ X.index_lattice (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.index_lattice (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.index_lattice (r ^ 2)) : ∃ l, (c : ℝ) • (chain_of_injective_reindexing a - e (chain_of_injective_reindexing a)) = (k : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.reindex_mem_iff_mem_lattice.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, period_pair_smul_1, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := exists_outside_lattice_span (e := e) fun l => by
    obtain ⟨a, ha⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat (is_rat_lattice_embedding l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨l, ha⟩)))
    rw [show chain_of_injective_reindexing (k • a) = k • chain_of_injective_reindexing a from map_nsmul matrix_to_period k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [weierstrass_p_add, period_pair_smul_1, period_pair_smul_1, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.index_lattice (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat (is_rat_lattice_embedding l)
    convert X.exponent b (IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨l, hb⟩) using 1
    refine IntegralPolynomials_4.chain_reindex_injective ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul matrix_to_period c _).trans (((congrArg _ (map_sub matrix_to_period _ _)).trans hl).trans
      (map_nsmul matrix_to_period k b).symm)
  replace range (a) : p a ∈ X.index_lattice (r ^ 2) := by
    rw [← X.reindex_mem_iff_mem_lattice, ← mem, hp, ← map_smul]
    exact range _
  have sym_reindex_eq_substitution (a b : auxiliary_index_type (Fin g)) : sym (chain_of_injective_reindexing a) (chain_of_injective_reindexing b) = auxiliary_polynomial_substitution_1 a b := by simp [sym, auxiliary_polynomial_substitution_1, chain_of_injective_reindexing, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => IntegralPolynomials_4.chain_reindex_injective ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← sym_reindex_eq_substitution, ← sym_reindex_eq_substitution, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => eq_zero_of_vanishes_on_chain X.exi_130 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.action_mem_index_lattice r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end NumberFieldEmbeddings_1
