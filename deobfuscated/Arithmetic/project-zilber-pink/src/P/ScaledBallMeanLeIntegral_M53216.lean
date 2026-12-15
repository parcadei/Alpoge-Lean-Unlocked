import P.EvalComplexityBound_M67650
import P.PeriodUniformization_M31849

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124)

theorem scaled_ball_mean_le_integral {n l : ℕ} [Fact l.Prime] {x : Fin n → ℚ_[l]} {z : ℚ_[l]} {t : ℝ} {m : ℕ} (ht : t * l ^ m < l)
    (H : ∀ s, 0 ≤ s → (∀ i, ‖x i‖ ≤ s) → ‖z‖ ≤ t * s) {s : ℝ} (s0 : 0 ≤ s) (h : ∀ i, ‖x i‖ ≤ s) : ‖z‖ ≤ ((l : ℝ) ^ m)⁻¹ * s := by
  have analytic_at_of_local_condition : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  by_cases e : x = 0
  · exact ((H 0 le_rfl fun i => by simp [e]).trans_eq (mul_zero t)).trans (by positivity)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 e
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (‖x ·‖) ⟨i, Finset.mem_univ i⟩
  have p : 0 < ‖x j‖ := (norm_pos_iff.2 hi).trans_le (hj i (Finset.mem_univ i))
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (z / x j) (-m)).2 (by
    rw [norm_div, zpow_add_one₀ analytic_at_of_local_condition.ne', _root_.zpow_neg, zpow_natCast, ← div_eq_inv_mul]
    exact ((div_le_iff₀ p).2 (H _ p.le fun i => hj i (Finset.mem_univ i))).trans_lt ((lt_div_iff₀ (by positivity)).2 ht))
  rw [norm_div, div_le_iff₀ p, _root_.zpow_neg, zpow_natCast] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h j) (by positivity))

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] (v : Val K)
def CyclotomicBaseField (h : complex_coordinate_condition n K) (r : ℝ) (g : transform_compatible n K) : Prop :=
  ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → Ari_100 v s x → ∃ y ∈ lo L h i, Ari_100 v s y ∧ Ari_100 v (|r| * s) (g *ᵥ x - y)
variable {L v} {g : GL (Fin n) K} {h : complex_coordinate_condition n K} {r : ℝ}
theorem inverse_level_compatibility : g ∈ preserves_product_and_polynomial L v h r ↔ (SeparatingLevelCoordinates v 1 g.1 ∧ CyclotomicBaseField L v h r g.1) ∧ SeparatingLevelCoordinates v 1 g⁻¹.1 ∧ CyclotomicBaseField L v h r g⁻¹.1 := Submonoid.mem_units_iff _ _
theorem level_bounds_and_inverse : g ∈ bounded_linear_family L v r ↔ g ∈ G L K ∧ (SeparatingLevelCoordinates v 1 g.1 ∧ SeparatingLevelCoordinates v |r| (g.1 - 1)) ∧ SeparatingLevelCoordinates v 1 g⁻¹.1 ∧ SeparatingLevelCoordinates v |r| (g⁻¹.1 - 1) :=
  Subgroup.mem_inf.trans (and_congr_right' (Submonoid.mem_units_iff _ _))
theorem arithmetic_family_sub_2 {a : Type} {x y : a → K} (p : Ari_100 v r x) (q : Ari_100 v r y) : Ari_100 v r (x - y) := by
  rw [sub_eq_add_neg]; exact Ari_100.add p fun i => by simpa using q i
end

variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
theorem separating_level_coordinates_ext {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) {A : transform_compatible D.n K} (h : SeparatingLevelCoordinates v r A) : SeparatingLevelCoordinates v r (b.ext K A) := fun i j => by
  rw [Int_101.ext, Matrix.sum_apply]
  refine log_sum_le_weighted_fibre_sum _ tendsto_inv_pow_at_top_zero fun k _ => ?_
  simpa only [one_mul, mul_one] using ((show SeparatingLevelCoordinates v 1 (finite_type_countable_fibre_relations K (b.O k * b.ι)) from fun _ _ => valuation_int_cast_le_one_5 v _).mul h one_pos.le tendsto_inv_pow_at_top_zero).mul
    (show SeparatingLevelCoordinates v 1 (finite_type_countable_fibre_relations K (b.X k)) from fun _ _ => valuation_int_cast_le_one_5 v _) (by positivity) one_pos.le i j
theorem extend_sub_one (A : transform_compatible D.n K) : b.ext K A - 1 = b.ext K (A - 1) := by
  have := congrArg (Int.castRingHom K).mapMatrix b.one.1
  rw [map_one, map_sum] at this
  rw [← this, Int_101.ext, Int_101.ext, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, RingHom.mapMatrix_apply, local_number_field_estimate]; rfl
end

variable {l : ℕ} [Fact l.Prime] {v : PadicComplexValuation l}
theorem padic_lie_coordinate_comparison (hε : ε ∈ exists_common_valuation_denominator D.L ℂ) {k : transform_compatible D.n ℚ_[l]} {k₁ : transform_compatible D₁.n ℚ_[l]}
    (e : ∀ σ : InvariantTensorStabilizer, b.J'.map σ * k₁.map v.κ = k.map v.κ * b.J'.map σ) (ist_101 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 k₁) {h : complex_coordinate_condition D₁.n ℚ_[l]} {h₀ : complex_coordinate_condition D.n ℂ}
    (hc : ∀ σ : InvariantTensorStabilizer, b.J'.map σ *ᵥ (v.κ ∘ h) = 0 ∨ ∃ ρ, v.DirectSumDecomposition ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h) = ρ ∘ h₀) {r B : ℝ} {c m : ℕ}
    (f : CyclotomicBaseField D.L v.toVal h₀ r (k.map v.κ)) (z : IntegralMatrixRealization D₁.L c h) (constantZero_1 : 0 ≤ B)
    (g : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad D₁.L ℂ (v.κ ∘ h)}, SeparatingLevelCoordinates v.toVal B π ∧ ∀ i, ∀ y ∈ wt D₁.L (v.κ ∘ h) i,
      (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (N : B * (l ^ q.factorization l * (|r| * l ^ q.factorization l)) * l ^ m < l) : CyclotomicBaseField D₁.L (exists_homogeneous_polynomial_over_algebra l) h ((l : ℝ) ^ m)⁻¹ k₁ := by
  intro i x homogeneous_relation_matrix s s0 lx
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero⟩ := g {j | ¬ j ≤ i}
  rw [Algebra.adjoin_singleton_eq_range_aeval] at p1
  obtain ⟨p, p1⟩ := p1
  obtain ⟨π, rfl⟩ : ∃ π' : transform_compatible D₁.n ℚ_[l], π'.map v.κ = π := ⟨_, by rw [aeval_matrix_map, valuation_bound_of_canonical_data]; exact p1⟩
  have l1 : (1 : ℝ) ≤ l ^ m := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
  have A : Ari_100 (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ m)⁻¹ * s) (π *ᵥ k₁ *ᵥ x) := fun j => scaled_ball_mean_le_integral N (fun s s0 lx => by
    have : ∀ σ : InvariantTensorStabilizer, ∃ y ∈ lo D.L (b.J'.map σ *ᵥ (v.κ ∘ h)) i, Ari_100 v.toVal (|r| * (l ^ q.factorization l * s))
        (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y) := fun σ => by
      have a1 := intertwiner_maps_lower_filtration (hom b hε σ _) (intertwiner_maps_lower_weight_space v.κ homogeneous_relation_matrix)
      have a2 := (separating_coordinates_map_automorphism v b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1 b.rat.2.2.2.1 σ).exi_110 (valuation_iff_arithmetic_family.2 lx) (by positivity) s0
      generalize b.J'.map σ *ᵥ (v.κ ∘ x) = u at a1 a2
      rcases hc σ with c0 | ⟨ρ, d, c0⟩ <;> rw [c0] at a1 ⊢
      · refine ⟨_, intertwiner_maps_lower_filtration (A := k.map v.κ) (by simp [finite_scale_index.L.ad_zero_2]) a1, fun j => ?_⟩
        rw [sub_self, Pi.zero_apply, map_zero]; positivity
      · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, -, y2⟩ := f i (ρ.symm ∘ u) (by simpa only [show ρ.symm ∘ ρ ∘ h₀ = h₀ from stabilizer_comp_symm ρ.symm h₀] using intertwiner_maps_lower_weight_space ρ.symm a1) _
          (by positivity) ((arithmetic_family_comp_iff (direct_sum_symm d)).2 a2)
        exact ⟨_, intertwiner_maps_lower_weight_space ρ mixed_anticommutator_eq_scaled_delta, by simpa only [comp_sub_1, aeval_preserves_congruence, bounded_automorphy_mono_3 d, stabilizer_comp_symm] using (arithmetic_family_comp_iff d).2 y2⟩
    choose y mixed_anticommutator_eq_scaled_delta y2 using this
    have E : v.κ ∘ (π *ᵥ k₁ *ᵥ x) = π.map v.κ *ᵥ ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ) := by
      rw [aeval_preserves_congruence, aeval_preserves_congruence, combine_residue_maps b (k₁.map v.κ *ᵥ _), mulVec_sum, mulVec_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mulVec_sub, mulVec_sub, weight_space_sup_induction (π.map v.κ *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
        (fun j a y m => (projection_eq_of_bracket_eq_zero j y m).2 (not_not.2 a)) (intertwiner_maps_lower_filtration (hom' b hε σ _) (mixed_anticommutator_eq_scaled_delta σ)), sub_zero, mulVec_mulVec _ (b.J'.map σ), e,
        ← mulVec_mulVec]
    have := p2.exi_110 (x := ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ)) (fun j => by
      rw [Finset.sum_apply]
      exact log_sum_le_weighted_fibre_sum _ (by positivity) fun σ _ => (separating_coordinates_map_automorphism v b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1 b.rat.2.2.1 σ).exi_110 (y2 σ) (by positivity) (by positivity) j)
      constantZero_1 (by positivity : (0 : ℝ) ≤ l ^ q.factorization l * (|r| * (l ^ q.factorization l * s)))
    rw [← E] at this
    exact (valuation_iff_arithmetic_family.1 this j).trans_eq (by ring)) s0 lx
  refine ⟨k₁ *ᵥ x - π *ᵥ k₁ *ᵥ x, integral_realization_induction z (fun y => y - π *ᵥ y ∈ lo D₁.L h i) (by simp) (fun x y p q => by
      simpa only [mulVec_add, add_sub_add_comm] using add_mem p q) (fun j _ y m => ?_) _,
    arithmetic_family_sub_2 (one_mul s ▸ ist_101.exi_110 lx one_pos.le s0) fun j => (A j).trans (mul_le_of_le_one_left s0 (inv_le_one_of_one_le₀ l1)), ?_⟩
  · have := projection_eq_of_bracket_eq_zero j _ ((mul_vec_mem_weight_space v.κ).2 m)
    rw [← aeval_preserves_congruence, ← torsion_valuation_of_unit_order v.κ] at this
    by_cases a : j ≤ i
    · rw [sub_mem_of_equal_images _ (this.2 (not_not.2 a)), sub_zero]; exact mem_lo_of_mem_wt_of_le a m
    · rw [sub_mem_of_equal_images _ (this.1 a), sub_self]; exact zero_mem _
  · rwa [sub_sub_cancel, abs_of_nonneg (by positivity)]

theorem exists_complex_point_of_maximal_ideal (hE : intermediate_field_matrix_condition_4) : subfield_generation_condition_2 := by
  intro c c₁
  obtain ⟨N, hN⟩ := number_field_extension_condition_holds_7 c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, component_mul_projection_apply, -, -, num, transcendence_basis_specialization_step⟩ := κ.on l m
  rw [component_mul_projection_apply]
  generalize κ.d l m = d at transcendence_basis_specialization_step
  have hε := s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : OrthogonalParitySystem κ.b (τ.v l) d.e₁ := ⟨transcendence_basis_specialization_step.on.1, fun σ n => (transcendence_basis_specialization_step.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have tendsto_inv_pow_at_top_zero := (τ.pl l m).2.2.2.1
  have ok : AffineRelationSystem κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← map_scaled_filtration (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ bounded_linear_family D.L (exists_homogeneous_polynomial_over_algebra l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : bounded_analytic_chart_of_prime (τ.v l) k ∈ local_matrix_subgroup τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 k₁ ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], CyclotomicBaseField κ.D₁.L (exists_homogeneous_polynomial_over_algebra l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have ist_101 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 k₁ := a1 ▸ separating_level_coordinates_ext κ.b one_pos.le (level_bounds_and_inverse.1 hk).2.1.1
    refine ⟨⟨ist_101, by rw [a1, extend_sub_one]; exact separating_level_coordinates_ext κ.b (abs_nonneg _) (level_bounds_and_inverse.1 hk).2.1.2⟩, fun h mul_height_le_exp_of_log_height => ?_⟩
    have z : IntegralMatrixRealization κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 mul_height_le_exp_of_log_height with rfl | rfl
      exacts [d.ty.1.conjugate_matrix_action_bound.1, d.ty.2]
    refine padic_lie_coordinate_comparison κ.b hε a2 ist_101 (h₀ := τ.h) (fun σ => ?_) (inverse_level_compatibility.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((integral_realization_comp_iff _).2 z)
      (valuation_iff_arithmetic_family.2 (d.norm_sq_mul_pow_le_sum_of_squares.1 h (by rcases List.mem_pair.1 mul_height_le_exp_of_log_height with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 mul_height_le_exp_of_log_height with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, transcendence_basis_specialization_step.on.2.2.1 ▸ b⟩
      · by_cases n : power_series_evaluation_condition (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← aeval_preserves_congruence, d.cut.2.2.2.2, torsion_valuation_of_unit_order, mulVec_zero])
        · exact (transcendence_basis_specialization_step.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos tendsto_inv_pow_at_top_zero, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) tendsto_inv_pow_at_top_zero.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have prime_bound_of_valuation_reduction : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := H k hk p0 k₁.1 (by rw [prime_bound_of_valuation_reduction])
  obtain ⟨tez_100, twm_100⟩ := H k⁻¹ (inv_mem hk) (map_inv (bounded_analytic_chart_of_prime (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [prime_bound_of_valuation_reduction]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← prime_bound_of_valuation_reduction] at a2
  obtain ⟨⟨⟨coordinate_field_condition_reindex, valuation_bound_polynomial_eval⟩, pt⟩, -⟩ := p0
  replace valuation_bound_polynomial_eval := fun σ : InvariantTensorStabilizer => mem_centralizer_pair_iff.1 valuation_bound_polynomial_eval _ ⟨σ, rfl⟩
  replace pt := fun a m => mem_iff_fixed.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (bounded_analytic_chart_of_prime (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (mem_weight_space_iff.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨level_bounds_and_inverse.2 ⟨g₁, u1, tez_100⟩, mem_centralizer_pair_iff.2 ?_⟩, mem_iff_fixed.2 ?_⟩, inverse_level_compatibility.2 ⟨⟨u1.1, mem_subfield_of_algebraic_sequence _ (by simp)⟩, tez_100.1, twm_100 _ (by simp)⟩⟩,
    inverse_level_compatibility.2 ⟨⟨u1.1, mem_subfield_of_algebraic_sequence _ (by simp)⟩, tez_100.1, twm_100 _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.projection_mul_eq (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [local_number_field_estimate, local_number_field_estimate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, transcendence_basis_specialization_step.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, transcendence_basis_specialization_step.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (valuation_bound_polynomial_eval (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine matrix_map_injective (τ.v l).κ (matrix_eq_of_conjugate_products κ.b fun σ => ?_)
      have := mem_centralizer_singleton_iff_1.1 ((s.mul_ad_eq_zero_of_weights.1.ww.2.2.2.2.2.2.2 _ (map_mem_generated_group (σ.symm : ℂ →+* ℂ) coordinate_field_condition_reindex)).1 (mem_centralizer_singleton_iff_1.2 (matrix_map_injective σ (by
        rw [local_number_field_estimate, local_number_field_estimate]; exact (exists_polynomial_period_bound σ (bounded_analytic_chart_of_prime (τ.v l) k).1).symm ▸ valuation_bound_polynomial_eval σ))) fun a m => mem_iff_fixed.2 (sub_mem_of_equal_images σ (by
        rw [aeval_preserves_congruence]; exact (exists_polynomial_period_bound σ (bounded_analytic_chart_of_prime (τ.v l) k).1).symm ▸ pt _ (mul_vec_mem_of_span σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← exists_polynomial_period_bound σ (k.1.map _), ← local_number_field_estimate, ← local_number_field_estimate]; exact congrArg (Matrix.map · σ) this
      rw [local_number_field_estimate, local_number_field_estimate, map_admissible_matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.iterated_directional_deriv.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.iterated_directional_deriv.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have spe_100 : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [comp_sub_1, aeval_preserves_congruence, mulVec_sub, mulVec_mulVec, transcendence_basis_specialization_step.on.2.1, ← mulVec_mulVec, transcendence_basis_specialization_step.on.2.2.2]
    have := t.projection_mul_vec_eq (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [aeval_preserves_congruence, mulVec_mulVec, a3, ← mulVec_mulVec, spe_100]
      rcases τ.sum_vanishes_iff_on_uniqueness_sets.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.mul_ad_eq_zero_of_weights.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end finite_scale_index.finitary_prime_condition.Adj_101
