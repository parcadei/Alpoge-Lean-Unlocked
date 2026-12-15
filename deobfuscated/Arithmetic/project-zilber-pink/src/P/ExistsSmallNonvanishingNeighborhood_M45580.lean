import P.PairedRepresentationBounds_M00384

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Metric

namespace PolynomialContinuity_1

variable {d : Type}

def derivation_residue_set (m : Option d →₀ ℕ) : d →₀ ℕ := Finsupp.comapDomain some m (Option.some_injective d).injOn

theorem derivation_residue_set_apply (m : Option d →₀ ℕ) (i : d) : derivation_residue_set m i = m (some i) := by
  simp [derivation_residue_set, Finsupp.comapDomain_apply]

theorem eval_complexify_eq_sum [Fintype d] (p : MvPolynomial d ℤ) (x : d → ℂ) :
    MvPolynomial.eval x (complexify_polynomial_1 p) = ∑ m ∈ p.support, ((p.coeff m : ℤ) : ℂ) * ∏ i, x i ^ m i := by
  rw [complexify_polynomial_1, MvPolynomial.eval_eq', MvPolynomial.support_map_of_injective _ (RingHom.injective_int _)]
  simp [MvPolynomial.coeff_map]

theorem eval_complexify_int [Fintype d] (p : MvPolynomial d ℤ) (a : d → ℤ) :
    MvPolynomial.eval (fun i => (a i : ℂ)) (complexify_polynomial_1 p) = ((MvPolynomial.eval a p : ℤ) : ℂ) := by
  rw [eval_complexify_eq_sum, MvPolynomial.eval_eq']
  push_cast
  rfl

theorem exists_small_nonvanishing_neighborhood [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ) (hX : 2 ≤ X) (hS : Pol_100 X h) (h0 : h ≠ 0) :
    ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
      ‖z‖ ≤ Real.exp (-X ^ 3) → MvPolynomial.eval (fun i => Option.elim i z y) (complexify_polynomial_1 h) ≠ 0 := by
  classical
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsum⟩ := hS
  set S := h.support with h_loc_17124
  have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun e => h0 (MvPolynomial.support_eq_empty.1 e))
  set com_109 := S.inf' hSn (fun m => m none) with matrix_comparison_of_local_data
  obtain ⟨m0, h_arg_11259, hm0⟩ := Finset.exists_mem_eq_inf' hSn (fun m => m none)
  set S0 := S.filter (fun m => m none = com_109) with hS0
  have h_mem_532 : m0 ∈ S0 := Finset.mem_filter.2 ⟨h_arg_11259, hm0.symm⟩
  set J : MvPolynomial d ℤ := ∑ m ∈ S0, MvPolynomial.monomial (derivation_residue_set m) (h.coeff m) with blo_104
  have h_mem_1158 : ∀ m ∈ S0, ∀ m' ∈ S0, derivation_residue_set m = derivation_residue_set m' → m = m' := by
    intro m hm m' hm' e
    ext i
    cases i with
    | none => rw [(Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hm').2]
    | some i =>
      have := DFunLike.congr_fun e i
      rwa [derivation_residue_set_apply, derivation_residue_set_apply] at this
  have h_mem_999 : J.coeff (derivation_residue_set m0) = h.coeff m0 := by
    rw [blo_104, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m0]
    · simp
    · intro m hm eva_108
      rw [if_neg]
      intro e
      exact eva_108 (h_mem_1158 m hm m0 h_mem_532 e)
    · intro hn
      exact absurd h_mem_532 hn
  have h_loc_16021 : J ≠ 0 := by
    intro e
    have k := h_mem_999
    rw [e, MvPolynomial.coeff_zero] at k
    exact (MvPolynomial.mem_support_iff.1 h_arg_11259) k.symm
  set N := ⌊X⌋₊ with hN
  have h_le_4383 : h.totalDegree ≤ N := Nat.le_floor exists_weighted_homogeneous_monic_relation
  have h_le_2241 : ∀ m ∈ S, ∑ i : d, m (some i) ≤ N := by
    intro m hm
    have k := MvPolynomial.le_totalDegree hm
    have mul_106 : ∑ i : d, m (some i) ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
      omega
    exact mul_106.trans ((le_of_eq_of_le (by rfl) k).trans h_le_4383)
  have h_lt_1289 : ∀ i, J.degreeOf i < ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)).card := by
    intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    have det_eq_weight_two_minor := MvPolynomial.support_sum hs
    rw [Finset.mem_biUnion] at det_eq_weight_two_minor
    obtain ⟨m, hm, eval2_smul_of_is_homogeneous⟩ := det_eq_weight_two_minor
    have := MvPolynomial.support_monomial_subset eval2_smul_of_is_homogeneous
    rw [Finset.mem_singleton] at this
    subst this
    rw [derivation_residue_set_apply]
    have k := h_le_2241 m (Finset.mem_filter.1 hm).1
    exact (Finset.single_le_sum (f := fun i : d => m (some i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans k
  obtain ⟨a, ha, h_loc_2793⟩ : ∃ a : d → ℤ, (∀ i, a i ∈ (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)) ∧
      MvPolynomial.eval a J ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h_loc_16021 (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset J _ h_lt_1289 hc)
  have h_loc_23074 : ∀ i, |(a i : ℝ)| ≤ X := by
    intro i
    obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (ha i)
    rw [← e, Finset.mem_range] at *
    have : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hn
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact this.trans (Nat.floor_le (by linarith))
  set complex_structure_intertwine : d → ℂ := fun i => (a i : ℂ) with complex_structure_intertwine_map
  have h_le_2515 : 1 ≤ ‖MvPolynomial.eval complex_structure_intertwine (complexify_polynomial_1 J)‖ := by
    rw [complex_structure_intertwine_map, eval_complexify_int, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs h_loc_2793
  have hcont : Continuous fun y : d → ℂ => MvPolynomial.eval y (complexify_polynomial_1 J) := MvPolynomial.continuous_eval _
  obtain ⟨δ, hδ, prime_measure_eq_3⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := complex_structure_intertwine)) (1 / 2) (by norm_num)
  refine ⟨a, min δ 1, lt_min hδ one_pos, h_loc_23074, fun y hy z h_loc_8439 hz => ?_⟩
  have h_lt_215 : dist y complex_structure_intertwine < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : dist y complex_structure_intertwine < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have h_le_8109 : 1 / 2 ≤ ‖MvPolynomial.eval y (complexify_polynomial_1 J)‖ := by
    have k := prime_measure_eq_3 h_lt_215
    rw [dist_eq_norm] at k
    have mul_106 := norm_sub_norm_le (MvPolynomial.eval complex_structure_intertwine (complexify_polynomial_1 J)) (MvPolynomial.eval y (complexify_polynomial_1 J))
    rw [norm_sub_rev] at mul_106
    linarith
  have hyb : ∀ i, ‖y i‖ ≤ Real.exp X := by
    intro i
    have shifted_commutator_sandwich_eq_zero : ‖y i - complex_structure_intertwine i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm (y - complex_structure_intertwine) i) (by rwa [← dist_eq_norm])
    have mul_106 : ‖complex_structure_intertwine i‖ ≤ X := by
      rw [complex_structure_intertwine_map]
      simp only [Complex.norm_intCast]
      exact h_loc_23074 i
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ‖y i‖ ≤ ‖y i - complex_structure_intertwine i‖ + ‖complex_structure_intertwine i‖ := by
      have := norm_add_le (y i - complex_structure_intertwine i) (complex_structure_intertwine i)
      rwa [sub_add_cancel] at this
    have scaled_product_le_scaled_sq := Real.add_one_le_exp X
    linarith
  have coordinate_height_bound_one : ‖z‖ ≤ 1 := hz.trans (by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ X ^ 3 := pow_nonneg (by linarith) 3
    linarith)
  set F : (Option d →₀ ℕ) → ℂ := fun m => ((h.coeff m : ℤ) : ℂ) * (z ^ m none * ∏ i, y i ^ m (some i)) with hF
  have number_field_polynomial_4 : MvPolynomial.eval (fun i => Option.elim i z y) (complexify_polynomial_1 h) = ∑ m ∈ S, F m := by
    rw [eval_complexify_eq_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hF, Fintype.prod_option]
    simp
  have h_loc_19144 : MvPolynomial.eval y (complexify_polynomial_1 J) = ∑ m ∈ S0, ((h.coeff m : ℤ) : ℂ) * ∏ i, y i ^ m (some i) := by
    rw [blo_104, complexify_polynomial_1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [derivation_residue_set_apply]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m => m none = com_109) F).symm
  set T := ∑ m ∈ S.filter (fun m => ¬ m none = com_109), F m with hT
  have hE : MvPolynomial.eval (fun i => Option.elim i z y) (complexify_polynomial_1 h) = z ^ com_109 * MvPolynomial.eval y (complexify_polynomial_1 J) + T := by
    rw [number_field_polynomial_4, hsplit, h_loc_19144, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hF]
    rw [(Finset.mem_filter.1 hm).2]
    ring
  set B : ℝ := Real.exp X ^ N with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hT : ‖T‖ ≤ ‖z‖ ^ (com_109 + 1) * B * Real.exp X := by
    rw [hT]
    refine (norm_sum_le _ _).trans ?_
    have k : ∀ m ∈ S.filter (fun m => ¬ m none = com_109), ‖F m‖ ≤ |((h.coeff m : ℤ) : ℝ)| * (‖z‖ ^ (com_109 + 1) * B) := by
      intro m hm
      obtain ⟨h_loc_8925, eva_108⟩ := Finset.mem_filter.1 hm
      have has_independent_restrictions : com_109 ≤ m none := Finset.inf'_le _ h_loc_8925
      have hgt : com_109 + 1 ≤ m none := by omega
      rw [hF, norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) coordinate_height_bound_one hgt) ?_ (by positivity) (by positivity)
      calc ∏ i, ‖y i ^ m (some i)‖ = ∏ i, ‖y i‖ ^ m (some i) := by simp [norm_pow]
        _ ≤ ∏ i, Real.exp X ^ m (some i) := by
          gcongr with i
          exact hyb i
        _ = Real.exp X ^ ∑ i, m (some i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B := pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (h_le_2241 m h_loc_8925)
    refine (Finset.sum_le_sum k).trans ?_
    rw [← Finset.sum_mul]
    have mul_106 : ∑ m ∈ S.filter (fun m => ¬ m none = com_109), |((h.coeff m : ℤ) : ℝ)| ≤ Real.exp X :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans hsum
    calc (∑ m ∈ S.filter (fun m => ¬ m none = com_109), |((h.coeff m : ℤ) : ℝ)|) * (‖z‖ ^ (com_109 + 1) * B)
        ≤ Real.exp X * (‖z‖ ^ (com_109 + 1) * B) := mul_le_mul_of_nonneg_right mul_106 (by positivity)
      _ = ‖z‖ ^ (com_109 + 1) * B * Real.exp X := by ring
  have h_loc_18716 : ‖z‖ * B * Real.exp X < 1 / 2 := by
    have shifted_commutator_sandwich_eq_zero : B ≤ Real.exp (X * X) := by
      rw [hB, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      nlinarith
    have mul_106 : ‖z‖ * B * Real.exp X ≤ Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz shifted_commutator_sandwich_eq_zero (by positivity) (by positivity)) (by positivity)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X ≤ Real.exp (-2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg X, mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2) (by positivity : (0 : ℝ) ≤ X ^ 2 + X + 1)]
    have scaled_product_le_scaled_sq : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  rw [hE]
  intro e
  have shifted_commutator_sandwich_eq_zero : ‖z ^ com_109 * MvPolynomial.eval y (complexify_polynomial_1 J)‖ = ‖T‖ := by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  rw [norm_mul, norm_pow] at shifted_commutator_sandwich_eq_zero
  have h_lt_49 : 0 < ‖z‖ ^ com_109 := pow_pos (norm_pos_iff.2 h_loc_8439) _
  have mul_106 : ‖z‖ ^ com_109 * (1 / 2) ≤ ‖z‖ ^ com_109 * ‖MvPolynomial.eval y (complexify_polynomial_1 J)‖ :=
    mul_le_mul_of_nonneg_left h_le_8109 h_lt_49.le
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ‖z‖ ^ (com_109 + 1) * B * Real.exp X = ‖z‖ ^ com_109 * (‖z‖ * B * Real.exp X) := by ring
  have scaled_product_le_scaled_sq : ‖z‖ ^ com_109 * (‖z‖ * B * Real.exp X) < ‖z‖ ^ com_109 * (1 / 2) := mul_lt_mul_of_pos_left h_loc_18716 h_lt_49
  linarith


end PolynomialContinuity_1

theorem auxiliary_polynomial_condition_holds : analytic_extension_condition_3 := fun d _ h X hX hS h0 => PolynomialContinuity_1.exists_small_nonvanishing_neighborhood h X hX hS h0

end SiegelGeometry.weighted_degree_sequence_condition
