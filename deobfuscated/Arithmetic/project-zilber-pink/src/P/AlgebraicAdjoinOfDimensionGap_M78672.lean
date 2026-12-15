import P.ExistsIterateCloseToConstant_M85999
import P.NormalizedWeightCoordinates_M83233
import P.Cont_Measure_M74882
import P.IsClosedBoundedCentralizer_M50359
import P.ExistsUniformValuationBoundOfIsAlgebra_M06671

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix Filter Topology finite_scale_index.L finite_scale_index.E finite_scale_index.E.comm_ring_condition MeasureTheory
open W (BoundedCentralizerWitness bifiltration_and_deriv_compatibility_of_over SubspaceDivisorData)
variable {D : IsHypersurfacePresentation} {r : ℕ} [hr : Fact r.Prime] [gp : Fact prime_power_residue_ring] {y : complex_coordinate_condition D.n ℝ}

variable (D) in
def level_subgroup_2 (M : ℕ) : Subgroup (measure_space_data D) where
  carrier := {g | ∃ γ ∈ D.norm_kronecker_eq_mul M, g.1 = exists_congruent_lift_of_small_coordinates ℝ γ}
  one_mem' := ⟨1, one_mem _, matrix_lift_one.symm⟩
  mul_mem' := fun ⟨γ, a, e⟩ ⟨δ, b, f⟩ => ⟨γ * δ, mul_mem a b, (congrArg₂ (· * ·) e f).trans (lift_mul_eq_lift_add γ δ).symm⟩
  inv_mem' := fun ⟨γ, a, e⟩ => ⟨γ⁻¹, inv_mem a, inv_eq_right_inv (e ▸ (lift_mul_inv_and_inv_mul γ).1)⟩
variable (D r) in
def measure_stabilizer_1 : Subgroup (measure_space_data D) where
  carrier := {g | ∃ α ∈ PeriodIsogenyData D r 3, g.1 = exists_positive_trace_ratio α}
  one_mem' := ⟨_, mem_period_isogeny_data hr.1.pos (one_mem _), ((ContinuousPrimeFamilies.map_integral_transform 1).trans matrix_lift_one).symm⟩
  mul_mem' := fun ⟨α, a, e⟩ ⟨β, b, f⟩ => ⟨α * β, period_isogeny_mul a b, (congrArg₂ (· * ·) e f).trans (matrix_transform_mul_1 α β).symm⟩
  inv_mem' := fun ⟨α, a, e⟩ => (doubled_coordinates_bound a).imp fun β h => ⟨h.1, inv_eq_right_inv (by rw [e, ← matrix_transform_mul_1, h.2, trace_ratio_one])⟩
theorem algebraic_adjoin_of_dimension_gap (g : measure_space_data D) : analytic_on_complex_ball.differential_height_family_condition D g.1 := ((gp.out D).2.2.1 g.1 g.2).1
theorem quadratic_form_action_invariant_1 (g : measure_space_data D) (y v : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D (g.1 *ᵥ y) (g.1 *ᵥ v) = quadratic_forms_eq_sum_embeddings D y v := by
  rw [quadratic_forms_eq_sum_embeddings, lie_matrix_subgroup.Int_100.quadratic_form_change_basis (algebraic_adjoin_of_dimension_gap g).1, (lie_matrix_subgroup.Int_100.inv_mul_vec_mul_vec_and_converse (algebraic_adjoin_of_dimension_gap g).1 v).1, quadratic_forms_eq_sum_embeddings]
theorem derivative_quotient_invariant (g : measure_space_data D) (y x : complex_coordinate_condition D.n ℝ) : deriv_div_sub_of_eigenvectors D (g.1 *ᵥ y) (g.1 *ᵥ x) = deriv_div_sub_of_eigenvectors D y x := by rw [deriv_div_sub_of_eigenvectors, ← mulVec_sub, quadratic_form_action_invariant_1, deriv_div_sub_of_eigenvectors]
theorem mem_level_iff_exists_representative (hu : ∀ α ∈ PeriodIsogenyData D r 3, bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D) : ∃ a : measure_stabilizer_1 D r →* transform_compatible D.n ℚ, (∀ δ, exists_positive_trace_ratio (a δ) = δ.1.1) ∧
    (∀ α, α ∈ PeriodIsogenyData D r 3 ↔ ∃ δ, a δ = α) ∧ ∀ M δ, δ.1 ∈ level_subgroup_2 D M ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ = a δ := by
  have i : Function.Injective (exists_positive_trace_ratio : transform_compatible D.n ℚ → _) := Matrix.map_injective Rat.cast_injective
  choose a a1 a2 using fun δ : measure_stabilizer_1 D r => δ.2
  exact ⟨⟨⟨a, i ((a2 1).symm.trans trace_ratio_one.symm)⟩, fun δ δ' => i (by rw [matrix_transform_mul_1, ← a2, ← a2, ← a2]; rfl)⟩, fun δ => (a2 δ).symm,
    fun α => ⟨fun m => ⟨⟨⟨_, hu α m⟩, α, m, rfl⟩, i (a2 _).symm⟩, fun ⟨δ, e⟩ => e ▸ a1 δ⟩, fun M δ => exists_congr fun γ =>
      and_congr_right' ⟨fun e => i ((ContinuousPrimeFamilies.map_integral_transform γ).trans (e.symm.trans (a2 δ))), fun e =>
        (a2 δ).trans ((congrArg exists_positive_trace_ratio e).symm.trans (ContinuousPrimeFamilies.map_integral_transform γ))⟩⟩
theorem monomial_circuit_antitone {M : ℕ} (h : 3 ∣ M) : level_subgroup_2 D M ≤ measure_stabilizer_1 D r := fun _ ⟨γ, a, e⟩ =>
  ⟨_, mem_period_isogeny_data hr.1.pos (generated_le_of_subset h a), e.trans (ContinuousPrimeFamilies.map_integral_transform γ).symm⟩
theorem lift_mem_bounded_centralizer (hu : ∀ α ∈ PeriodIsogenyData D r 3, bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D) {γ} (m : γ ∈ D.norm_kronecker_eq_mul 3) : exists_congruent_lift_of_small_coordinates ℝ γ ∈ BoundedCentralizerWitness D :=
  ContinuousPrimeFamilies.map_integral_transform (K := ℝ) γ ▸ hu _ (mem_period_isogeny_data hr.1.pos m)
theorem conjugate_mem_scaled_level (add_le_mul_add_div : 3 < r) (hu : ∀ α ∈ PeriodIsogenyData D r 3, bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D) (j : ℕ) : (level_subgroup_2 D (3 * r ^ j)).relIndex (level_subgroup_2 D 3) ≠ 0 ∧
    ∀ α ∈ measure_stabilizer_1 D r, ∃ i, ∀ γ ∈ level_subgroup_2 D (3 * r ^ i), α⁻¹ * γ * α ∈ level_subgroup_2 D (3 * r ^ j) := by
  refine ⟨?_, fun α m => ?_⟩
  · let ψ : D.norm_kronecker_eq_mul 3 →* measure_space_data D := ⟨⟨fun γ => ⟨_, lift_mem_bounded_centralizer hu γ.2⟩, Subtype.ext matrix_lift_one⟩, fun _ _ => Subtype.ext (lift_mul_eq_lift_add _ _)⟩
    have : NeZero (3 * r ^ j) := ⟨(mul_pos three_pos (pow_pos hr.1.pos j)).ne'⟩
    rw [show level_subgroup_2 D 3 = Subgroup.map ψ ⊤ from Subgroup.ext fun g => ⟨fun ⟨γ, a, e⟩ => ⟨⟨γ, a⟩, trivial, Subtype.ext e.symm⟩,
      fun ⟨γ, _, e⟩ => ⟨γ, γ.2, (congrArg Subtype.val e).symm⟩⟩, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    refine (Subgroup.finiteIndex_of_le (H := ((Units.map (local_parameter (ZMod (3 * r ^ j))).toMonoidHom).comp (D.norm_kronecker_eq_mul 3).subtype).ker)
      (K := (level_subgroup_2 D (3 * r ^ j)).comap ψ) fun γ e => ⟨γ, ((canonical_heights D _).1 _).2 ⟨(((canonical_heights D 3).1 _).1 γ.2).1, fun p q => ?_⟩, rfl⟩).index_ne_zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ ((map_sub (local_parameter (ZMod (3 * r ^ j))) γ.1.1 1).trans
      (sub_eq_zero.2 ((congrArg Units.val e).trans (map_one _).symm))) p q)
  obtain ⟨a, -, a2, a3⟩ := mem_level_iff_exists_representative hu
  obtain ⟨δ, rfl⟩ : ∃ δ : measure_stabilizer_1 D r, δ.1 = α := ⟨⟨α, m⟩, rfl⟩
  refine (aeval_map_subring (l := r) (‖intermediate_field_of_polynomial_hypotheses ℚ_[r] (a δ⁻¹)‖ * ‖intermediate_field_of_polynomial_hypotheses ℚ_[r] (a δ)‖) (pow_pos (tendsto_inv_pow_at_top_zero (l := r)) j)).exists.imp fun i l γ g => ?_
  obtain ⟨ε, rfl⟩ : ∃ ε : measure_stabilizer_1 D r, ε.1 = γ := ⟨⟨γ, monomial_circuit_antitone (dvd_mul_right _ _) g⟩, rfl⟩
  obtain ⟨γ', b, e⟩ := (a3 _ ε).1 g
  refine (a3 _ (δ⁻¹ * ε * δ)).2 (prime_isogeny_norm_estimate add_le_mul_add_div ((a2 _).2 ⟨_, rfl⟩) (lt_of_le_of_lt (show ‖intermediate_field_of_polynomial_hypotheses ℚ_[r] _ - 1‖ ≤ _ from ?_) l))
  have k : intermediate_field_of_polynomial_hypotheses ℚ_[r] (a δ⁻¹) * intermediate_field_of_polynomial_hypotheses ℚ_[r] (a δ) = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  replace b : ‖intermediate_field_of_polynomial_hypotheses ℚ_[r] (a ε) - 1‖ ≤ _ := e ▸ exists_congruence_lift_1 b
  rw [map_mul, map_mul, map_mul, map_mul, mul_left_comm, ← mul_assoc]
  generalize intermediate_field_of_polynomial_hypotheses ℚ_[r] (a δ⁻¹) = X, intermediate_field_of_polynomial_hypotheses ℚ_[r] (a ε) = Y, intermediate_field_of_polynomial_hypotheses ℚ_[r] (a δ) = W at k b ⊢
  rw [show X * Y * W - 1 = X * (Y - 1) * W by rw [mul_sub, sub_mul, mul_one, k]]
  exact norm_mul_le_of_le (norm_mul_le_of_le le_rfl b) le_rfl

instance : SecondCountableTopology (measure_space_data D) :=
  have : SecondCountableTopology (transform_compatible D.n ℝ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℝ))
  inferInstance
variable [MeasurableSpace (measure_space_data D)] [BorelSpace (measure_space_data D)] (ν : Measure (measure_space_data D)) [ν.IsHaarMeasure]
omit hr in
theorem eli_100 {N} (h : NormalizedWeightCoordinates (D.exists_exponential_summability y) N) {B U : Set (measure_space_data D)} {M R : ℕ} (M0 : 0 < M) (b : ∀ g ∈ B, NumberFieldGenerationBounds (D.exists_exponential_summability y) R g.1 ∧ NumberFieldGenerationBounds (D.exists_exponential_summability y) R g⁻¹.1)
    (u : ∀ g, N (g.1 - 1) ≤ D.n ^ 2 * R * (D.n ^ 2 * (M : ℝ)⁻¹) → g ∈ U) : ν B ≤ (((2 * (M * R) + 1) ^ D.n) ^ D.n : ℕ) * ν U := by
  obtain ⟨s, f, c, f1, f2⟩ := h.cell M R M0
  rw [← c, ← nsmul_eq_mul]
  refine (measure_mono (t := ⋃ a ∈ s, {g ∈ B | f g.1 = a}) fun g m => Set.mem_iUnion₂.2 ⟨_, (f1 _ (b g m).1).1, m, rfl⟩).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_))
  obtain e | ⟨g, m, rfl⟩ := Set.eq_empty_or_nonempty {g ∈ B | f g.1 = a}
  · simp [e]
  refine (measure_mono (t := (g⁻¹ * ·) ⁻¹' U) fun k w => u (g⁻¹ * k) ?_).trans_eq (measure_preimage_mul ν g⁻¹ U)
  rw [show (g⁻¹ * k).1 - 1 = g⁻¹.1 * (k.1 - g.1) from (congrArg _ (congrArg Subtype.val (inv_mul_cancel g)).symm).trans (mul_sub _ _ _).symm]
  exact (h.mul _ _).trans (mul_le_mul (f1 _ (b g m).2).2 (f2 _ _ w.2) (h.nn _) (by positivity))
theorem exists_positive_divisor_index (hu : ∀ α ∈ PeriodIsogenyData D r 3, bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D) (hy : y ∈ D.X) [DiscreteTopology (level_subgroup_2 D 3)] {c V : ℕ} {p : ℕ → complex_coordinate_condition D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ i, 0 < m i ∧ SubspaceDivisorData D 1 (arithmeticAction_1 γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, SubspaceDivisorData D 1 y (p i) → m i ≤ {γ ∈ D.norm_kronecker_eq_mul 3 | SubspaceDivisorData D c (arithmeticAction_1 γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) :
    ∃ F, IsFundamentalDomain (level_subgroup_2 D 3) F ν ∧ ν F ≤ ν {g | deriv_div_sub_of_eigenvectors D y (g.1 *ᵥ y) ≤ c ^ 2} * V := by
  have cd : ∀ x, Continuous fun g : measure_space_data D => deriv_div_sub_of_eigenvectors D x (g.1 *ᵥ y) := fun x =>
    have := ((continuous_subtype_val (p := (· ∈ BoundedCentralizerWitness D))).matrix_mulVec (continuous_const (y := y))).sub (continuous_const (y := x))
    this.dotProduct (continuous_const.matrix_mulVec this)
  refine (continuous_measure_condition_holds _ ν _).imp fun F h => ⟨h.1, (h.2 (fun i => {g | SubspaceDivisorData D 1 (g.1 *ᵥ y) (p i)}) (fun i => {g | 0 < m i ∧ deriv_div_sub_of_eigenvectors D (p i) (g.1 *ᵥ y) ≤ c ^ 2})
    m (fun i => (MeasurableSet.const _).inter (isClosed_le (cd _) continuous_const).measurableSet) (fun g => ?_) fun i g b => ?_).trans ?_⟩
  · obtain ⟨γ, a, i, b, d⟩ := v1 _ ((algebraic_adjoin_of_dimension_gap g).2 y hy)
    exact ⟨⟨_, lift_mem_bounded_centralizer hu a⟩, ⟨γ, a, rfl⟩, i, b, show SubspaceDivisorData D 1 ((exists_congruent_lift_of_small_coordinates ℝ γ * g.1) *ᵥ y) _ from mulVec_mulVec y _ g.1 ▸ d⟩
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    exact ((v2 i).2 _ b).trans (Function.Embedding.encard_le ⟨fun γ => ⟨⟨_, lift_mem_bounded_centralizer hu γ.2.1⟩, ⟨γ, γ.2.1, rfl⟩, e,
      show deriv_div_sub_of_eigenvectors D (p i) ((exists_congruent_lift_of_small_coordinates ℝ γ.1 * g.1) *ᵥ y) ≤ c ^ 2 by rw [← mulVec_mulVec]; exact γ.2.2.2⟩, fun a b e =>
        Subtype.ext (Units.ext (Matrix.map_injective (Int.cast_injective (α := ℝ)) (congrArg (·.1.1) e)))⟩)
  refine (ENNReal.tsum_le_tsum (g := fun i => ν {g | deriv_div_sub_of_eigenvectors D y (g.1 *ᵥ y) ≤ c ^ 2} * ENNReal.ofReal (m i : ℝ)⁻¹) fun i => ?_).trans ?_
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    obtain ⟨v, -, k, -⟩ := ((gp.out D).2.2.2.2 y hy).2.2.1 _ (v2 i).1
    obtain ⟨g, k⟩ : ∃ g : measure_space_data D, p i = g.1 *ᵥ y := ⟨⟨_, (gp.out D).2.1 v⟩, k⟩
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 e), ENNReal.ofReal_natCast, ← div_eq_mul_inv, ← measure_preimage_mul ν g]
    exact ENNReal.div_le_div_right (measure_mono fun a b => by
      have : deriv_div_sub_of_eigenvectors D (p i) ((g.1 * a.1) *ᵥ y) ≤ c ^ 2 := b.2
      rwa [k, ← mulVec_mulVec, derivative_quotient_invariant] at this) _
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
  exact mul_le_mul_right (iSup_le fun s => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (v3 s)) _

end finite_scale_index.polynomial_differentiation_condition_1.M
