import P.ExistsRationalIntertwinerOfWeightVanis_M61678

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.LT.A RankedValueSpace RankedValueSpace.K RankedValueSpace.A Complex IsLocalRing Filter
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials WeightedPullbackData)
variable {n l p : ℕ}

def sum_mul_map_sub_sum (H : WeightedLieBasis n l) (ν : Fin n → Fin l → ℤ) (t : Fin n × Fin n × Finset (Fin n) × (Fin n → ℤˣ)) : Fin l → ℤ :=
  (2 : ℤ) • (H.wt t.1 - H.wt t.2.1) - ∑ o ∈ t.2.2.1, ((1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o) • H.wt o
def GermExpressionBound (e : Loc p) (H : WeightedLieBasis n l) (k : Fin n) (ν : Fin l → ℤ) (u : Fin l → e.Wˣ) : Prop :=
  (∀ v, e.valuation_ring_endomorphism (exi_103 u v) = (exi_103 u (v - (v ⬝ᵥ ν) • H.wt k)).1) ∧ (∀ a b, H.wt a ≠ H.wt b → IsUnit ((exi_103 u (H.wt a)).1 - exi_103 u (H.wt b))) ∧
    IsUnit ((exi_103 u (H.wt k)).1 ^ (2 * (p - 1)) - 1)
theorem coefficient_property_of_finite_expansion (w : automorphic_norm_condition_1) (e : Loc p) {H : WeightedLieBasis n l} {s op m ν h k ν₁} (r : WeightedAutomorphyData H s op m ν h) (hk : k ∈ s) (h_loc_10482 : 8 < p)
    (g : ∀ t, sum_mul_map_sub_sum H ν t ≠ 0 → (2 : ResidueField e.W) ^ (sum_mul_map_sub_sum H ν t ⬝ᵥ ν₁) ≠ 1) {u : Fin l → e.Wˣ} {ζ : Fin n → e.Wˣ} {h_loc_4676 : e.Wˣ} {ε : Fin n → ℤˣ}
    (u1 : ∀ k, e.valuation_ring_endomorphism (u k) = u k) (mem_subfield_of_algebraic_sequence : ∀ v, residue e.W (exi_103 u v) = 2 ^ (v ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (H.wt o ⬝ᵥ ν₁) • ν o)))
    (triple_sub_one_mul_eq_zero : exi_103 u (H.wt k) = 1) (z0 : ∀ j : ℤ, ¬ (p + 1 : ℤ) ∣ j → IsUnit ((h_loc_4676 ^ j).1 - 1))
    (map_zeta_ratio_inv_action : ∀ o ∈ s, o ≠ k → residue e.W (ζ o) = (2 ^ (H.wt o ⬝ᵥ ν₁)) ^ (ε o : ℤ) ∧ e.valuation_ring_endomorphism (ζ o) = ζ o)
    (determinant_product_equations_of_fintype : residue e.W (ζ k) = residue e.W h_loc_4676 ^ (ε k : ℤ) ∧ e.valuation_ring_endomorphism (ζ k) = (ζ k)⁻¹.1) : GermExpressionBound e H k (ν k) (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) := by
  classical
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using int_cast_ne_zero_of_nat_abs_lt e.v.hp.1 (prime_cast_residue_eq_zero w e) two_ne_zero (by simpa using h_loc_10482.trans' (by norm_num))
  have c := r.homogeneous_triple_comparison k (r.definable_coordinate_bounds k hk)
  have L : ∀ v, exi_103 (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) v = exi_103 u v * ∏ o ∈ s, ζ o ^ (v ⬝ᵥ ν o) := fun v => by rw [binary_lie_comparison_property.unit_pairing_mul_left, monomial_product_eq_dot_product]
  generalize (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u' at *
  have ProjectiveBoxChart : exi_103 u' (H.wt k) = ζ k ^ (2 : ℤ) := by
    rw [L, triple_sub_one_mul_eq_zero, one_mul, Finset.prod_eq_single_of_mem k hk fun o a b => by rw [r.dot_singleton_coordinate hk a b.symm, zpow_zero], c.two]
  have zp : ∀ {F : Type} [CommRing F] (φ : e.W →+* F) (a : e.Wˣ) (j : ℤ), φ (a ^ j).1 = (Units.map (φ : e.W →* F) a ^ j).1 := fun φ a j => by
    rw [← map_zpow]; rfl
  have projective_line_zero_count : ∀ (a : e.Wˣ) (j : ℤ), residue e.W (a ^ j).1 = residue e.W a ^ j := fun a j => (zp _ a j).trans (Units.val_zpow_eq_zpow_val _ _)
  have S1 : ∀ v, e.valuation_ring_endomorphism (exi_103 u' v) = (exi_103 u' v * ζ k ^ (2 * -(v ⬝ᵥ ν k))).1 := fun v => by
    rw [L, ← Finset.mul_prod_erase s _ hk, mul_assoc, mul_right_comm, ← _root_.zpow_add]
    simp only [Units.val_mul, map_mul, map_weighted_sum_of_fixed u1, Units.coe_prod, map_prod, zp]
    congr 2
    · rw [show Units.map (e.valuation_ring_endomorphism : e.W →* e.W) (ζ k) = (ζ k)⁻¹ from Units.ext determinant_product_equations_of_fintype.2, _root_.inv_zpow']; congr 2; ring
    · exact Finset.prod_congr rfl fun o a => by
        rw [show Units.map (e.valuation_ring_endomorphism : e.W →* e.W) (ζ o) = ζ o from Units.ext (map_zeta_ratio_inv_action o (Finset.mem_erase.1 a).2 (Finset.mem_erase.1 a).1).2]
  have nz : ∀ j : ℤ, residue e.W (ζ k ^ j).1 = 1 → (p + 1 : ℤ) ∣ j := fun j a => by_contra fun b =>
    ((z0 _ (mt (ε k).dvd_mul_left.1 b)).map (residue e.W)).ne_zero (by rw [map_sub, map_one, projective_line_zero_count, _root_.zpow_mul, ← determinant_product_equations_of_fintype.1, ← projective_line_zero_count, a, sub_self])
  refine ⟨fun v => ?_, fun a b ne => (residue_ne_zero_iff_isUnit _).1 fun z => ?_, (residue_ne_zero_iff_isUnit _).1 fun z => ?_⟩
  · rw [S1, _root_.zpow_mul, ← ProjectiveBoxChart, sub_eq_add_neg, ← neg_smul, binary_lie_comparison_property.evaluation_add]
    simp only [exi_103, ← Finset.prod_zpow, ← _root_.zpow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rw [← sub_add_cancel (H.wt a) (H.wt b), binary_lie_comparison_property.evaluation_add, Units.val_mul, ← sub_one_mul, map_mul, map_sub] at z
    replace z := sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right ((Units.isUnit _).map _).ne_zero)
    have z' := residue_endomorphism_congruence w e z
    rw [S1, Units.val_mul, map_mul, z, map_one e.valuation_ring_endomorphism, map_one, one_mul] at z'
    have com_109 : (H.wt a - H.wt b) ⬝ᵥ ν k = 0 := by
      have := Int.eq_zero_of_abs_lt_dvd (nz _ z') (by
        have := c.norm_sq_mul_pow_le_sum_of_squares a; have := c.norm_sq_mul_pow_le_sum_of_squares b
        rw [sub_dotProduct, abs_lt]; omega)
      omega
    have bounded_complexity_polynomial_locus : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ), ∏ o ∈ s, (2 : ResidueField e.W) ^ f o = 2 ^ ∑ o ∈ s, f o := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s b ih => rw [Finset.prod_insert b, Finset.sum_insert b, zpow_add₀ two, ih]
    refine g (a, b, s, ε) (fun y => ?_) ?_
    · have frame_residual : ∀ o ∈ s, (H.wt a - H.wt b) ⬝ᵥ ν o = 0 := fun o t => by
        have := congrArg (· ⬝ᵥ ν o) y
        simp only [sum_mul_map_sub_sum, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at this
        rw [Finset.sum_eq_single_of_mem o t fun o' a b => by rw [r.dot_singleton_coordinate a t b, mul_zero], (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o t)).two] at this
        exact (mul_eq_zero.1 (show (ε o : ℤ) * _ = 0 by linarith)).resolve_left (ε o).ne_zero
      rw [sum_mul_map_sub_sum, Finset.sum_eq_zero fun o t => by rw [frame_residual o t, mul_zero, zero_smul], sub_zero] at y
      exact ne (sub_eq_zero.1 ((smul_eq_zero.1 y).resolve_left two_ne_zero))
    · rw [L, Units.val_mul, map_mul, mem_subfield_of_algebraic_sequence, Units.coe_prod, map_prod, Finset.prod_congr rfl (g := fun o =>
        2 ^ (H.wt o ⬝ᵥ ν₁ * ε o * (H.wt a - H.wt b) ⬝ᵥ ν o)) fun o t => (em (o = k)).elim (fun q => by rw [q, com_109]; simp) fun q => by
          rw [projective_line_zero_count, (map_zeta_ratio_inv_action o t q).1, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc], bounded_complexity_polynomial_locus, ← zpow_add₀ two, map_one] at z
      rw [← z]
      simp only [sum_mul_map_sub_sum, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub, dotProduct_sum, dotProduct_smul,
        sub_add, ← Finset.sum_sub_distrib]
      congr 2
      exact Finset.sum_congr rfl fun o _ => by ring
  · rw [ProjectiveBoxChart, map_sub, map_one, sub_eq_zero, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul] at z
    have := Int.le_of_dvd (by omega) (dvd_sub (dvd_mul_left (p + 1 : ℤ) 4) (nz _ z))
    omega

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p}
theorem map_witt_units {n l} (H : WeightedLieBasis n l) (u : Fin l → e.Wˣ) : bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds H u) = exists_uniform_fixed_space_bounds H fun k => Units.map (witt_linear_map e.toLoc : e.W →* ℂ) (u k) := map_weight_diagonal H (witt_linear_map e.toLoc) u
variable (e) in
def NormalizedWeightCoordinates : Prop := ∀ ν (z : e.Wˣ) (k : ℕ), e.valuation_ring_endomorphism z = z → ∃ (θ : transform_compatible D.n ℚ) (u : Fin e.l₀ → e.Wˣ), int_102 D p θ ∧
  trdeg_of_independent_coordinate_polynomials θ D.y₀ = D.y₀ ∧ intermediate_field_of_polynomial_hypotheses θ * e.P₀ = e.P₀ * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) ∧ (∀ k, e.valuation_ring_endomorphism (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (exi_103 u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : InvariantTensorStabilizer) V, matrix_pair_compatible_1 e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → exi_103 u w = 1)
variable {s op m ν h k T} (t : RationalBoxApproximation e) (r : WeightedAutomorphyData e.H₀ s op m ν h) (permuted_coordinate_valuation_gap : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, CanonicalAnticommutationRelations e.P₀ σ a k) (translated_coordinate_estimate : k ∈ s)
  (hT : exists_uniform_bound_of_small_sq_integral T = Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ antilinear_part_eq o ∨ v = e.P₀ *ᵥ antilinear_part_eq (op o)})
include t r permuted_coordinate_valuation_gap translated_coordinate_estimate
theorem RationalBoxApproximation.exists_independent_subfamily_span_eq (exists_nonarchimedean_approximation : local_lifts_and_unit_condition) (h_loc_10482 : 8 < p) (hm : ∀ o ∈ s, (m o).natAbs < p) (τ : Fin D.n → e.Wˣ) (η : Fin D.n → ℤˣ)
    (ht : ∀ o ∈ s, e.valuation_ring_endomorphism (τ o) = (τ o ^ (η o : ℤ)).1 ∧ residue e.W (τ o) ^ 4 ≠ 1)
    (ap : ∀ (J : Set (Fin D.n)) (x : complex_coordinate_condition D.n e.W) (k : ℕ),
      (∀ (σ : InvariantTensorStabilizer) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.valuation_ring_endomorphism (x i) = x i ∧ (i ∉ J → x i = 0)) →
      ∃ (a : complex_coordinate_condition D.n ℚ) (x' : complex_coordinate_condition D.n e.W), block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
        ∀ i, e.valuation_ring_endomorphism (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i) :
    ∃ y ∈ D.X, ∃ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, CanonicalAnticommutationRelations e.P₀ σ a k ∧ e.H₀.wt a = v}, ∃ (ζ : Fin D.n → e.Wˣ) (ε : Fin D.n → ℤˣ),
      block_mem_lie_algebra_iff y = e.P₀ *ᵥ g *ᵥ e.P₀⁻¹ *ᵥ block_mem_lie_algebra_iff D.y₀ ∧
      block_mem_lie_algebra_iff y - block_mem_lie_algebra_iff D.y₀ ∈ Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ antilinear_part_eq o ∨ v = e.P₀ *ᵥ antilinear_part_eq (op o)} ∧
      (∀ o ∈ s, residue e.W (ζ o) = residue e.W (τ o) ^ (ε o : ℤ) ∧ e.valuation_ring_endomorphism (ζ o) = (ζ o ^ (η o : ℤ)).1) ∧ ∀ σ : InvariantTensorStabilizer, ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ,
        S σ ((e.P₀ * g) *ᵥ h o) = ((ε : ℤ) : ℂ) • (e.P₀ * g) *ᵥ h o' ∧ σ (witt_linear_map e.toLoc (ζ o)) = witt_linear_map e.toLoc (ζ o') ^ (ε : ℤ) := by
  classical
  have d := t.d
  have f := r.definable_coordinate_bounds k translated_coordinate_estimate
  have valuation_int_eq_one_of_not_dvd_1 : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → ∃ b : e.W, z * b = 1 ∧ e.valuation_ring_endomorphism b = b := fun z a b => by
    have u := (residue_ne_zero_iff_isUnit (z : e.W)).1 (map_intCast (residue e.W) z ▸ int_cast_ne_zero_of_nat_abs_lt e.v.hp.1 (prime_cast_residue_eq_zero t.w e.toLoc) a b)
    exact u.exists_right_inv.imp fun c q => ⟨q, u.mul_left_cancel (by rw [q, ← map_intCast e.valuation_ring_endomorphism, ← map_mul, q, map_one])⟩
  obtain ⟨hf, f1, f2⟩ := valuation_int_eq_one_of_not_dvd_1 2 two_ne_zero (by omega)
  choose! m768693 m1 dot_product_singleton_words using fun o u => valuation_int_eq_one_of_not_dvd_1 (m o) (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).ne (hm o u)
  choose! exists_continuous_polynomial_divided_difference d1 d2 using fun o u => exists_witt_lift t.w e.toLoc exists_nonarchimedean_approximation (by omega) (τ o) (η o) (ht o u).1 (ht o u).2
  have mul_vec_mem_valuation_ring : ∀ o, e.H₀.wt o ≠ 0 → op (op o) = o := fun o u =>
    (e.H₀.one _ _ (by rw [(r.homogeneous_triple_comparison _ (r.homogeneous_triple_comparison o u).coroot_bracket_basis).exi_106, (r.homogeneous_triple_comparison o u).exi_106, neg_neg]) u).symm
  have on : ∀ o ∈ s, op o ∉ s := fun o u v => by
    have c := r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)
    have c1 := c.deriv_eq_sub_base_value
    have c2 := c.two
    have := r.dot_singleton_coordinate v u fun q => by rw [q] at c1; omega
    omega
  obtain ⟨a₁, y, mixed_anticommutator_eq_scaled_delta, y2⟩ := ap {a | ∃ σ, CanonicalAnticommutationRelations e.P₀ σ a k} (fun a => if a ∈ s then 1 else if op a ∈ s ∧ e.H₀.wt a ≠ 0 then 2 * exists_continuous_polynomial_divided_difference (op a) * m768693 (op a) else 0) 1
    (fun σ i j q => ⟨fun ⟨_, u⟩ => ⟨_, d.anticommutation_trans (d.anticommutation_symm q ((d.sj σ).exists_definable_point q ((d.sj _).weight_ne_zero_of_entry_ne_zero u f))) u f⟩, fun ⟨_, u⟩ => ⟨_, d.anticommutation_trans q u f⟩⟩) fun i =>
      ⟨by split_ifs with a b; exacts [map_one _, by rw [map_mul, map_mul, d1 _ b.1, dot_product_singleton_words _ b.1, map_ofNat], map_zero _], fun q => by
        rw [if_neg fun a => q ((permuted_coordinate_valuation_gap i).1 ⟨i, a, .inl rfl⟩), if_neg fun a => q ((permuted_coordinate_valuation_gap i).1 ⟨_, a.1, .inr (mul_vec_mem_valuation_ring i a.2).symm⟩)]⟩
  have bounded_relation_complexity_of_section_coordinate : RationalAutomorphismLevel e.P₀ fun i => witt_linear_map e.toLoc (y i) := by have := d.finite_family_of_ordered_iso a₁; rwa [mixed_anticommutator_eq_scaled_delta, d.arithmetic_function_family_of_intertwining] at this
  obtain ⟨a₀, m₀, n₀⟩ := d.transformed_form_ne_zero
  have galois_valuation_estimate := d.mab_100 r m₀ (fun o u => n₀ o (r.definable_coordinate_bounds o u)) bounded_relation_complexity_of_section_coordinate
  have c₀ := d.coeff_add_2 (M.block_mem_of_residue (rational_cast_mem_real_span m₀))
  have r₀ := d.finite_family_of_ordered_iso a₀
  choose! transfer_of_algebraic_independent_images eva_110 shifted_commutator_sandwich_eq_zero mul_106 using fun o u => factorial_mem_prime_of_log_norm_bound t.w e.toLoc (c := exists_bounded_projective_scaling e.H₀ o (e.P₀⁻¹ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a₀))) (by
    rw [adjoint_chart_relation, ad, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (mul_vec_entry_mem (t.exists_uniform_residue_bound (A := e.K) fun w => w.1.2).2 (fun j => LT.rational_coordinate_eq_block a₀ ▸ SubfieldClass.ratCast_mem e.K (a₀ j)) i)
      (intCast_mem _ _)) (n₀ o (r.definable_coordinate_bounds o u)) (d.galois_map_projective_scaling r₀ c₀ (d.anticommutation_refl t.exists_combined_theta_data.1))
  generalize e.P₀⁻¹ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a₀) = x₀ at *
  obtain ⟨N, ⟨y₁, distinguished_field_element_1, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt))).eventually galois_valuation_estimate).and
      (eventually_all.2 fun o => eventually_gt_atTop (transfer_of_algebraic_independent_images o).toNat)).exists
  have exists_factorial_unit_bound : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ (ad_sq_sub_two_i_smul_ad_eq_zero e.toLoc)
  push_cast at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  have hx : ∀ o ∈ s, witt_linear_map e.toLoc (p * (eva_110 o * p ^ (N - transfer_of_algebraic_independent_images o - 1).toNat)) = p ^ N * exists_bounded_projective_scaling e.H₀ o x₀ := fun o u => by
    have := hN o
    rw [mul_106 o u, map_mul, map_mul, map_pow, map_natCast, mul_left_comm, mul_left_comm (_ ^ N), ← pow_succ', ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (ad_sq_sub_two_i_smul_ad_eq_zero e.toLoc)]
    congr 2; omega
  have map_ring_bifiltration_exp_mul_exp : witt_linear_map e.toLoc hf = 2⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [map_ofNat] using congrArg (witt_linear_map e.toLoc) f1)
  have unit_equation_ratio_height_le : ∀ o ∈ s, (p ^ N * z o) ^ 2 = (p ^ N * exists_bounded_projective_scaling e.H₀ o x₀) ^ 2 + m o / 2 * witt_linear_map e.toLoc (y o) * witt_linear_map e.toLoc (y (op o)) := fun o u => by
    rw [mul_pow, map_zeta_ratio_inv_action o u, inv_pow]; field_simp
  choose! Z ζ ε e1 e2 spe_100 using fun o u => d2 o u ((p * (eva_110 o * p ^ (N - transfer_of_algebraic_independent_images o - 1).toNat)) ^ 2 + m o * hf * y o * y (op o)) (p ^ N * z o)
    (by simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, shifted_commutator_sandwich_eq_zero o u, f2, (y2 _).1]) (by
      have bracket_quadratic_form_le := (residue_eq_iff_dvd_sub t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 o).2.2)
      have definable_formula_exists_arrays := (residue_eq_iff_dvd_sub t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 (op o)).2.2)
      rw [if_pos u] at bracket_quadratic_form_le
      rw [if_neg (on o u), mul_vec_mem_valuation_ring o (r.definable_coordinate_bounds o u), if_pos ⟨u, (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).coroot_bracket_basis⟩] at definable_formula_exists_arrays
      rw [map_add, map_pow, map_mul, map_natCast, prime_cast_residue_eq_zero t.w, zero_mul, zero_pow two_ne_zero, zero_add, map_mul, map_mul, bracket_quadratic_form_le, definable_formula_exists_arrays, ← map_mul, ← map_mul]
      exact congrArg _ (by push_cast at f1; linear_combination (m o * m768693 o * exists_continuous_polynomial_divided_difference o) * f1 + exists_continuous_polynomial_divided_difference o * m1 o u))
    (by rw [unit_equation_ratio_height_le o u, map_add, map_pow, hx o u, map_mul, map_mul, map_mul, map_ring_bifiltration_exp_mul_exp, map_intCast, div_eq_mul_inv])
  have z0 : ∀ o ∈ s, (p : ℂ) ^ N * z o ≠ 0 := fun o u => e1 o u ▸ ((Z o).isUnit.map _).ne_zero
  obtain ⟨g, g1, g2⟩ := r.eventually_exists_algebraic_model (A := e.w.V.toSubring) (Ψ := {v | ∃ a σ, CanonicalAnticommutationRelations e.P₀ σ a k ∧ e.H₀.wt a = v}) (fun o => p ^ N * exists_bounded_projective_scaling e.H₀ o x₀)
    (fun i => witt_linear_map e.toLoc (y i)) (fun o => p ^ N * z o) fun o u => by
      obtain ⟨b, hb⟩ := (residue_ne_zero_iff_isUnit (Z o + p * (eva_110 o * p ^ (N - transfer_of_algebraic_independent_images o - 1).toNat) : e.W)).1 (by
        simp [prime_cast_residue_eq_zero t.w, ((Z o).isUnit.map (residue e.W)).ne_zero])
      have q := congrArg (witt_linear_map e.toLoc) hb
      rw [map_add, hx o u, e1 o u] at q
      refine ⟨⟨_, ((permuted_coordinate_valuation_gap _).1 ⟨o, u, .inl rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, ⟨_, ((permuted_coordinate_valuation_gap _).1 ⟨o, u, .inr rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, z0 o u,
        q ▸ (b.isUnit.map _).ne_zero, unit_equation_ratio_height_le o u, ?_, ?_⟩
      · simpa [← e1 o u, map_ring_bifiltration_exp_mul_exp, div_eq_mul_inv] using witt_linear_map_mem e.toLoc (-y o * ((Z o)⁻¹.1 * hf))
      · simpa [← q, div_eq_mul_inv] using witt_linear_map_mem e.toLoc (y (op o) * b⁻¹.1)
  refine ⟨y₁, distinguished_field_element_1, g, g1, ζ, ε, ?_, ?_, spe_100, fun σ o u => ?_⟩
  · rw [determinant_product_equations_of_fintype, g2 _ (d.coeff_add_2 (M.block_mem_of_residue e.exi_138.1.2.2))]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun o u => ?_))
    have := right_ne_zero_of_mul (z0 o u)
    rw [inv_pow]
    match_scalars <;> field_simp
  · simp only [determinant_product_equations_of_fintype, mulVec_add, d.is_analytic_over_of_involution_preserving, add_sub_cancel_left, mulVec_sum, mulVec_smul, mulVec_sub]
    exact sum_mem fun o u => Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inl rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inl rfl)⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inr rfl)⟩)))) (Submodule.subset_span ⟨o, u, .inl rfl⟩))
  have weierstrass_polynomial : ∀ o ∈ s, (e.P₀ * g) *ᵥ h o = (p ^ N * z o)⁻¹ • ((p : ℂ) ^ N • e.P₀ *ᵥ (exists_bounded_projective_scaling e.H₀ o x₀ • h o) +
      e.P₀ *ᵥ (witt_linear_map e.toLoc (y o) • antilinear_part_eq o + witt_linear_map e.toLoc (y (op o)) • antilinear_part_eq (op o))) := fun o u => by
    rw [← mulVec_mulVec, g2 _ (r.co o).1, Finset.sum_eq_single_of_mem o u fun o' a b => by rw [(r.co o).2, r.dot_singleton_coordinate a u b]; simp, (r.co o).2,
      (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).two, ← mulVec_smul, ← mulVec_add, ← mulVec_smul]
    exact congrArg _ (by module)
  obtain ⟨o₁, q⟩ := d.exists_linear_relation_witness σ o
  obtain ⟨_, q'⟩ := (permuted_coordinate_valuation_gap o).1 ⟨o, u, .inl rfl⟩
  obtain ⟨o', u', definable_formula_exists_arrays⟩ := (permuted_coordinate_valuation_gap o₁).2 ⟨_, d.anticommutation_trans q q' f⟩
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := d.exists_primitive_root_decomposition_1 r r₀ c₀ bounded_relation_complexity_of_section_coordinate u u' (definable_formula_exists_arrays.imp (· ▸ q) (· ▸ q))
  refine ⟨o', u', ?_⟩
  rw [weierstrass_polynomial o u, weierstrass_polynomial o' u', e2 o u, e2 o' u', map_smul_semilinear, map_add, map_smul_semilinear, t1, t2, map_inv₀, map_div₀, map_add, map_sub, map_one, map_pow, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show σ (p ^ N * z o) ^ 2 = (p ^ N * z o') ^ 2 by
    rw [← map_pow, unit_equation_ratio_height_le o u, unit_equation_ratio_height_le o' u', map_add, integral_base_of_positive_level, map_pow, map_mul, mul_pow, matrix_submodule_bound_combined, map_pow, map_natCast, mul_pow]) with q | q
  · exact ⟨1, by simp [q]⟩
  · exact ⟨-1, by simp [q, inv_neg, sub_eq_add_neg]⟩
include hT
theorem RationalBoxApproximation.exists_rational_intertwiner_of_weight_vanishing (galois_valuation_estimate : NormalizedWeightCoordinates e) {finset_spec} (z : ∀ a σ, CanonicalAnticommutationRelations e.P₀ σ a k → e.H₀.wt a ⬝ᵥ finset_spec = 0) {b : e.Wˣ} (c : e.valuation_ring_endomorphism b = b) : ∃ (θ : transform_compatible D.n ℚ) (u : Fin e.l₀ → e.Wˣ),
    int_102 D p θ ∧ intermediate_field_of_polynomial_hypotheses θ * e.P₀ = e.P₀ * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) ∧ (∀ k, e.valuation_ring_endomorphism (u k) = u k) ∧ (∀ w, (p : e.W) ∣ (exi_103 u w).1 - (b ^ (w ⬝ᵥ finset_spec)).1) ∧
      exi_103 u (e.H₀.wt k) = 1 ∧ (∀ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, CanonicalAnticommutationRelations e.P₀ σ a k ∧ e.H₀.wt a = v}, Commute (bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u)) g) ∧
      (∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses T D.y₀, integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials θ x = x) ∧ ∀ α, integral_matrix_polynomial_bound.ThetaRelationEmbedding D e.r 3 T α → Commute α θ := by
  obtain ⟨θ, u, a1, -, a2, a3, le_one_sub_inv_mul⟩ := galois_valuation_estimate finset_spec b 1 c
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := t.d.exists_rational_intertwiner_of_weight_vanishing r permuted_coordinate_valuation_gap (r.definable_coordinate_bounds k translated_coordinate_estimate) hT (a2.trans (congrArg _ (map_witt_units _ _))) z fun w q =>
    Units.ext ((map_unit_word _ _ _).symm.trans (by rw [(le_one_sub_inv_mul w).2 q]; exact map_one _))
  exact ⟨θ, u, a1, a2, a3, fun w => pow_one (p : e.W) ▸ (le_one_sub_inv_mul w).1, Units.ext (eq_zero_of_witt_linear_map_eq_zero e.toLoc ((map_unit_word _ _ _).trans (by rw [evr_100]; simp))),
    fun g q => map_witt_units e.H₀ u ▸ blm_100 g (root_submonoid_le (fun i a b _ _ => root_element_mem a b (Subring.mem_top _)) q), def_100, par_102 _ _⟩
omit t r permuted_coordinate_valuation_gap translated_coordinate_estimate hT
theorem period_pairing_of_rank_condition (w : automorphic_norm_condition_1) (exists_nonarchimedean_approximation : local_lifts_and_unit_condition) (ap : polynomial_coefficient_condition_5) (exists_integral_regular_representation : prime_matrix_bound_condition) (galois_valuation_estimate : matrix_descent_1) (matrix_transform_bound_mono_1 : scale_valuation_restriction_condition) (rk : prime_matrix_condition_30) : period_lattice_pairing_1 := fun D C g complexity_select_option => by
  classical
  have d := prime_matrix_condition_holds_2 D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.lie_compatible_of_orthogonal_splitting f
  choose h hh using fun o => exists_weighted_automorphy_factor d.σ (ν o)
  obtain ⟨c₁, h₁⟩ := paired_splitting_comparison exists_nonarchimedean_approximation (fun (J : Finset _) π => ConvexCoordinateChart g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ antilinear_part_eq i = if i ∈ J then antilinear_part_eq i else 0)
    (fun J π π' a b => sub_eq_zero.1 (ConvexCoordinateChart.integral_family_over_fraction_field g.hH.1 (fun y => (a.1 y).sub_left (b.1 y)) fun i f => by rw [sub_mulVec, a.2 i f, b.2 i f, sub_self]))
    fun J π σ a => ⟨a.1.map σ, fun i f => by
      have : S σ (antilinear_part_eq i) = antilinear_part_eq i := funext fun j => show σ (antilinear_part_eq i j) = _ by by_cases e : j = i <;> simp [e]
      rw [← this, ← apply_mul_vec, a.2 i f, apply_ite (S σ), map_zero]⟩
  obtain ⟨c₂, -, h₂⟩ := ap D C g complexity_select_option
  obtain ⟨c₃, -, h₃⟩ := galois_valuation_estimate D C g complexity_select_option
  obtain ⟨ν₁, c₄, h₄⟩ := exists_field_endomorphism_of_stable_prime (sum_mul_map_sub_sum g.H₀ ν)
  obtain ⟨h_loc_8047, -, h₅, -⟩ := d.σ.exists_uniform_factorial_threshold
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_loc_8047 + 8, by omega, fun p _ e u l F exists_unique_adic_variable_lift i f exists_valuation_comparison_family => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : NormalizedWeightCoordinates e := h₃ p e u (by omega)
  subst u
  have t : RationalBoxApproximation e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (prime_cast_residue_eq_zero w e.toLoc)
  have fr := (frame_iff_differential_system (s := e.toHomogeneousMonomialCircuit)).1 exists_unique_adic_variable_lift.fr.1
  have q := d.surjective_intertwiner_of_projection fr exists_unique_adic_variable_lift.fr.2.2
  obtain ⟨V, stable_under_fiber_extension⟩ := q.stable_under_fiber_extension
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.exists_definable_point a₀ f
  obtain ⟨s, r, translated_coordinate_estimate, permuted_coordinate_valuation_gap⟩ := d.mem_of_iterate_smul_relation (fun o f => (matrix_transform_bound_mono_1 D _ _ _ _ complexity_select_option d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, not_countable_image_ball⟩, W, tez_100, twm_100, analytic_tensor_entry⟩ := matrix_transform_bound_mono_1 D _ _ _ _ complexity_select_option d k f₀
  obtain ⟨k₁, r₁⟩ := d.exists_linear_relation_witness σ₁ k
  have f₁ := (d.sj σ₁).weight_ne_zero_of_entry_ne_zero r₁ f₀
  obtain ⟨T, matrix_comparison_of_valuative_condition, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => not_countable_image_ball (by rw [d.semilinear_image_eq_smul_column r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (permuted_coordinate_valuation_gap a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.anticommutation_trans u (d.anticommutation_symm r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.anticommutation_trans u r₁ f₀⟩⟩
  obtain ⟨π, cd, h_loc_14093, h_loc_9111, h_arg_10715⟩ := proj_comp_smul_add (mul_ad_eq_zero_of_weights e.hH.1) (W := W.map (bounded_weighted_family_estimate e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.lie_bracket_intertwining x
    exact ⟨_, tez_100 x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ antilinear_part_eq j = antilinear_part_eq j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := h_loc_9111 _ (h_loc_14093 (antilinear_part_eq j))
    conv_lhs at b => rw [cd.homogeneous_gradient_estimate e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.homogeneous_gradient_estimate e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have valuation_bound_polynomial_eval : ∀ j a, witt_linear_map e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (witt_linear_map e.toLoc) *ᵥ antilinear_part_eq j) a := fun j a => by simp
  have trace_mul_nilpotent_eq_zero : AuxiliaryHypotheses e.H π i := ⟨eq_of_weighted_matrix_eq ((action_mul_apply _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (h_loc_9111 _ (h_loc_14093 x)))),
    fun y => eq_of_weighted_matrix_eq (by
      rw [action_mul_apply, action_mul_apply, show bounded_weighted_family_estimate e (ad e.H.L e.W y) = ad e.H.L ℂ (witt_linear_map e.toLoc ∘ y) from Matrix.ext fun a b =>
        show witt_linear_map e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => eq_zero_of_witt_linear_map_eq_zero e.toLoc (by
        rw [valuation_bound_polynomial_eval, h_loc_9111 _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, twm_100, (mulVec_mulVec _ _ _).trans (q.homogeneous_gradient_estimate a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨h_loc_4676, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (exists_nonarchimedean_approximation.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, exists_ring_maps_with_nilpotent_images⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using int_cast_ne_zero_of_nat_abs_lt e.v.hp.1 (prime_cast_residue_eq_zero w e.toLoc) two_ne_zero (by omega))
  have projective_line_zero_count : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.valuation_ring_endomorphism (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← exists_ring_maps_with_nilpotent_images]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.valuation_ring_endomorphism : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [exists_ring_maps_with_nilpotent_images, map_ofNat]))))⟩
  obtain ⟨y, distinguished_field_element_1, g, g1, ζ, ε, mixed_anticommutator_eq_scaled_delta, y2, e1, e2⟩ := t.exists_independent_subfamily_span_eq r permuted_coordinate_valuation_gap translated_coordinate_estimate exists_nonarchimedean_approximation (by omega) (fun o u => (h₅ (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u))).trans_lt (by omega))
    (fun o => if o = k then h_loc_4676 else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using map_zeta_ratio_inv_action, fun z => ((determinant_product_equations_of_fintype 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : sum_mul_map_sub_sum e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [sum_mul_map_sub_sum, (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).exi_106, Finset.sum_empty]; module
      exact ⟨by simpa using (projective_line_zero_count _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.definable_coordinate_bounds o u)) (by
        rw [← z, (projective_line_zero_count _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, -⟩ := t.exists_rational_intertwiner_of_weight_vanishing r permuted_coordinate_valuation_gap translated_coordinate_estimate hT nm (finset_spec := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (permuted_coordinate_valuation_gap a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.dot_singleton_coordinate v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o v)).exi_106, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [exists_ring_maps_with_nilpotent_images, map_ofNat])
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := coefficient_property_of_finite_expansion w e.toLoc r translated_coordinate_estimate (by omega) h₄ (ε := ε) (ζ := ζ) blm_100 (fun v => ((residue_eq_iff_dvd_sub w e.toLoc).2 (def_100 v)).trans (projective_line_zero_count _).1) par_102 determinant_product_equations_of_fintype
    (fun o u b => by simpa [b, (projective_line_zero_count _).1] using e1 o u) (by simpa using e1 k translated_coordinate_estimate)
  have γ := (exists_uniform_factorial_threshold d.σ).1
  obtain ⟨g', g2, gg⟩ := binary_lie_comparison_property.exists_right_inverse γ.toPairedRepresentationBounds g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, CanonicalAnticommutationRelations e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    root_submonoid_le fun i a _ _ c => root_element_mem_1 a (AddSubgroup.mem_top _) c
  have lm := d.period_embedding_of_projective_criterion.mul (local_bounds_iff_integral_multiple.2 (γ.product_automorphism_of_fixed_vectors (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := binary_lie_comparison_property.mul_reverse_mul_eq_one d.r gg
  have h_loc_7498 := mul_eq_one_comm.1 pp
  have bounded_relation_complexity_of_section_coordinate := fun σ => exists_intermediate_field_with_indep_generators r lm pp (fun o => Units.map (witt_linear_map e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [map_witt_units, exists_uniform_fixed_space_bounds]; simp only [map_prod, map_zpow, monomial_product_eq_dot_product]] at bounded_relation_complexity_of_section_coordinate
  have ra' : ∀ σ : InvariantTensorStabilizer, (e.P₀ * g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← binary_lie_comparison_property.germ_map_mul_1, action_mul_apply, ← mul_assoc (_ * g), mul_assoc _ g, ← (auxiliary_height_bound g g1).eq, ← mul_assoc e.P₀, ← evr_100, mul_assoc (intermediate_field_of_polynomial_hypotheses θ₁), mul_assoc (intermediate_field_of_polynomial_hypotheses θ₁),
      mul_assoc (intermediate_field_of_polynomial_hypotheses θ₁), Matrix.map_mul, bounded_relation_complexity_of_section_coordinate, show (intermediate_field_of_polynomial_hypotheses θ₁).map σ = intermediate_field_of_polynomial_hypotheses θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.exists_uniform_residue_bound (A := e.w.V.toSubring) (witt_linear_map_mem e.toLoc)
  have ite_101 : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (exists_ring_maps_with_nilpotent_images ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    matrix_mul_entry_mem (matrix_mul_entry_mem (matrix_mul_entry_mem c.1 (matrix_entry_mem_1 ite_101 (le g1))) fun _ _ => witt_linear_map_mem e.toLoc _) (matrix_mul_entry_mem (matrix_entry_mem_1 ite_101 (le g2)) c.2)
  obtain ⟨θ', t1, t2, matrix_submodule_bound_combined⟩ := exists_integral_regular_representation D p e.w _ _ y distinguished_field_element_1 e.v.hp.1 (local_bounds_iff_integral_multiple.1 ((lm.mul (local_bounds_iff_integral_multiple.2 (map_witt_units e.H₀ u ▸ binary_lie_comparison_property.torus_action_is_parabolic _))).mul (lm.exi_104 pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_loc_7498, one_mul, ← mul_assoc (bounded_weighted_family_estimate e _), ← action_mul_apply, binary_lie_comparison_property.germ_inverse_identities,
      show bounded_weighted_family_estimate e (1 : transform_compatible D.n e.W) = 1 from map_one (witt_linear_map e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [mixed_anticommutator_eq_scaled_delta, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), h_loc_7498, one_mulVec, ← mulVec_mulVec, map_witt_units,
      fixed_space_matrix_mul_vec (d.coeff_add_2 (M.block_mem_of_residue e.exi_138.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := q.conditional_height_data (root_submonoid_le (fun i a b _ _ => root_element_mem a b (Subring.mem_top _)) g2)
  have polynomial_bound_of_joint_filtration : g₀ * bounded_weighted_family_estimate e F = bounded_weighted_family_estimate e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, level_subgroup_of_matrix_and_polynomial, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have valuation_bound_weighted_family : ∀ u, bounded_weighted_family_estimate e F * e.P₀ * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) = bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H fun k => exi_103 u (V k)) * (bounded_weighted_family_estimate e F * e.P₀) := fun u => by
    rw [map_witt_units, map_witt_units, stable_under_fiber_extension.exists_uniform_fixed_space_bounds]
    exact congrArg (exists_uniform_fixed_space_bounds e.H · * _) (funext fun k => Units.ext (map_unit_word _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.lie_compatible_of_orthogonal_splitting f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 bounded_relation_complexity_of_section_coordinate ra' en c evr_100 blm_100 def_100 par_102 auxiliary_height_bound projective_line_zero_count hc hh
  refine ⟨T, θ', fun j => (exi_103 u (e.H.wt j ᵥ* V)).1, π, y, ⟨distinguished_field_element_1, mem_real_span_of_rational_duals.2 fun φ => ?_⟩, g₀, lift_compatibility_of_intertwining, matrix_comparison_of_valuative_condition, trace_mul_nilpotent_eq_zero, ⟨t2, matrix_submodule_bound_combined, frame_iff_differential_system.2 (fr.exists_alg_equiv_of_fixed_values ((exists_uniform_factorial_threshold e.hH.1).1.product_automorphism_of_fixed_vectors lift_compatibility_of_intertwining)
    (local_bounds_iff_integral_multiple.1 (lm.mul (d.period_embedding_of_projective_criterion.exi_104 d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.affine_lie_morphism_of_torsion_fixed, one_mul, pp]) (by simp only [mixed_anticommutator_eq_scaled_delta, ← mulVec_mulVec]) polynomial_bound_of_joint_filtration), ?_,
      fun a b ne => ?_, fun a z => by simp [z, binary_lie_comparison_property.unit_product_zero], fun a => ?_⟩, ⟨i, trace_mul_nilpotent_eq_zero, by simpa only [← stable_under_fiber_extension i k a₀] using mul_vec_eq_zero_of_det_ne_zero⟩, fun ν₂ b exists_bounded_integer_kernel_generators exists_subst_hom_preserving_constant => ?_⟩
  · convert mem_cell_iff_scaled_bounds.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [block_mem_lie_algebra_iff]
  · rw [polynomial_bound_of_joint_filtration, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_loc_7498, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, valuation_bound_weighted_family]
    simp only [exists_uniform_fixed_space_bounds, weighted_sum_comp_vec_mul, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', deformed_anticommutator⟩ := q.row b
    simpa only [← stable_under_fiber_extension _ _ x1, ← stable_under_fiber_extension _ _ deformed_anticommutator] using s2 a' b' fun z => ne (q.row_weight_eq_of_column_weight_eq x1 deformed_anticommutator z)
  · obtain ⟨b, x1⟩ := e.hH.1.weight_reflection_mem ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, cusp_projection_eq, sub_vecMul, smul_vecMul, ← stable_under_fiber_extension i k a₀, ← dotProduct_mulVec, q.local_orbit_comparison stable_under_fiber_extension a₀ ci (r.homogeneous_triple_comparison k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, dot_product_reflection, exists_valuation_comparison_family, mul_zero, sub_zero]
  obtain ⟨finset_spec, rfl, x1, -⟩ := q.lift stable_under_fiber_extension ν₂
  obtain ⟨θ, v, v1, v2, v3, le_mul_pow_succ_of_div_le, -, integer_height_one_prime, v6, h_le_5573⟩ := t.exists_rational_intertwiner_of_weight_vanishing r permuted_coordinate_valuation_gap translated_coordinate_estimate hT nm (finset_spec := finset_spec) (fun a σ u => by
    have x0 := (stable_under_fiber_extension.dot_singleton_coordinate a₀ finset_spec).trans exists_bounded_integer_kernel_generators.1
    rcases analytic_tensor_entry σ with ⟨o, z, deformed_anticommutator, cubic_parameter_bound⟩ | deformed_anticommutator
    · obtain rfl := d.weight_partner_unique u (d.anticommutation_of_bounded cubic_parameter_bound) f₀
      exact deformed_anticommutator.elim (fun deformed_anticommutator => deformed_anticommutator ▸ x0) fun deformed_anticommutator => by rw [binary_lie_comparison_property.weight_dot_eq_neg_of_add_eq_zero deformed_anticommutator, x0, neg_zero]
    by_cases! o : ∃ j, (bounded_weighted_family_estimate e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (stable_under_fiber_extension.dot_singleton_coordinate o finset_spec).trans (exists_bounded_integer_kernel_generators.2 j (funext fun b => eq_zero_of_witt_linear_map_eq_zero e.toLoc ((valuation_bound_polynomial_eval j b).trans ((congrFun (h_arg_10715 _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, cubic_parameter_bound, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ antilinear_part_eq k)) z
      rw [deformed_anticommutator z cubic_parameter_bound, mulVec_zero, d.semilinear_image_eq_smul_column u f₀, mulVec_smul, mulVec_mulVec, q.homogeneous_gradient_estimate o (q.weight_ne_zero_of_entry_ne_zero o ((d.sj σ).weight_ne_zero_of_entry_ne_zero u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) exists_subst_hom_preserving_constant
  refine ⟨θ, _, tendsto_padic_of_pow_dvd_sub (u := fun k => exi_103 v (V k)) fun k => map_weighted_sum_of_fixed v3 _, v1, ?_, fun a a' => ?_, rat_matrix_map_injective ?_, v6, h_le_5573⟩
  · rw [← Matrix.mul_one (_ * intermediate_field_of_polynomial_hypotheses θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (intermediate_field_of_polynomial_hypotheses θ), v2, ← Matrix.mul_assoc, valuation_bound_weighted_family, action_mul_apply, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [exists_uniform_fixed_space_bounds, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [weighted_sum_comp_vec_mul, dotProduct_mulVec]; exact le_mul_pow_succ_of_div_le _, dvd_zero _]
  · have deformed_anticommutator : intermediate_field_of_polynomial_hypotheses θ = e.P₀ * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have cubic_parameter_bound : Commute (bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ v)) (bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← action_mul_apply, ← action_mul_apply, binary_lie_comparison_property.germ_map_mul_1, binary_lie_comparison_property.germ_map_mul_1, mul_comm]
    have delta_le_initial_mul_pow_two := (((integer_height_one_prime g g1).mul_right cubic_parameter_bound).mul_right (integer_height_one_prime g' g2)).eq
    rw [matrix_lift_mul_2, matrix_lift_mul_2, t1, deformed_anticommutator]
    linear_combination (norm := noncomm_ring) e.P₀ * delta_le_initial_mul_pow_two * e.P₀⁻¹            + e.P₀ * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ v) * d.affine_lie_morphism_of_torsion_fixed * g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) * g' * d.affine_lie_morphism_of_torsion_fixed * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ v) * e.P₀⁻¹

end finite_scale_index.period_coordinate_list.MatrixModules
