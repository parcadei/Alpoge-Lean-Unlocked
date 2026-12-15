module
public import P.ExistsBoundedPowerExpansion_M31982
public import P.WeightedSizeLe_M80595
public import P.LogModulusLe_M07797
import all P.LogModulusLe_M07797

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ} {Ω : Type} {ψ φ : Type}

private theorem PivotPairData.polynomial_index_size_bound (hG : Num_100 G) {R : Type} [Field R] {ν : WeightedRingFiltration R} {c : PivotPairData s ψ φ}
    (hs : s.UniformBasisBound b) (hc : c.UniformBasisBound b) {q : R} (hq : ν.size q ≤ b) (h_mem_1918 : ν.size q⁻¹ ≤ b) (f : φ)
    (j : dimension_indexed_polynomial_indices s.σ.g) : ν.size (c.eval_weighted_homogeneous_scale q q⁻¹ f j) ≤ G^[5] b := by
  rcases j with j | (_ | _)
  · have h_loc_9582 : 8 * (8 * s.σ.g - 8) ≤ G^[4] b :=
      hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := 1) (by norm_num)) (eight_mul_genus_sub_eight_le_iterate hG (i := 0) hs.model.prime_matrix_condition_of_siegel_geometry)
    have he : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.epsilon_le_one_div_hundred f)).trans (by rw [mul_one]; exact h_loc_9582)
    have hA : c.A * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.epsilon_le_one_div_hundred f)).trans (by rw [mul_one]; exact hG.hei_100 4 hc.unit_action)
    simp only [PivotPairData.eval_weighted_homogeneous_scale]
    exact ν.size_ite_le hG (ν.pow_le_span_bounded_monomials hG (hG.hei_100 4 hq) he) (ν.pow_le_span_bounded_monomials hG (hG.hei_100 4 h_mem_1918) hA)
  · exact ν.nonneg_of_filtration_level hG
  · exact ν.one_le_log_norm_discr_sum hG

private theorem AdjoinedPolynomialFamily.size_le_iterated_basis_bound (hG : Num_100 G) {R : Type} [CommRing R] {ν : WeightedRingFiltration R} {κ : Type}
    {N i : ℕ} {t : AdjoinedPolynomialFamily κ N R} (ht : t.UniformBasisBound ν (G^[i] b)) {z : R} (hz : z ∈ t.exists_sum_mul_of_mem_gen) :
    ν.size z ≤ G^[i + 2] b := by
  rcases hz with hz | hz
  · obtain ⟨c, ⟨k, l⟩, rfl⟩ := Set.mem_iUnion.1 hz
    exact ν.exp_bound_of_scale_separation hG (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG (ht.eqn c) l) k
  · obtain ⟨γ, k, rfl⟩ := Set.mem_iUnion.1 hz
    exact hG.up (ν.exp_bound_of_scale_separation hG (ht.trace γ) k) (by omega)

theorem LocalPolynomialData.PlaceAssignment.auxiliary_index_card_le {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
    {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {C : LocalPolynomialData la X e} {c : PivotPairData s ψ φ} {lam : chart_finite_index s.σ.g → ℝ}
    {B J : ℝ} (F : C.PlaceAssignment c lam B) (hB : 0 ≤ B) (blo_104 : B ≤ J) :
    (field_weight_filtration X.F J).size (F.U : X.F) ≤ 1 ∧ (field_weight_filtration X.F J).size (F.q : X.F) ≤ 1 := by
  have h_loc_13168 : B ≤ ((1 : ℕ) : ℝ) * max 1 J := by rw [Nat.cast_one, one_mul]; exact blo_104.trans (le_max_right _ _)
  exact ⟨size_nat_cast_le_of_log_le ((F.log_height_parameter_bound hB).trans h_loc_13168), size_nat_cast_le_of_log_le (F.log_modulus_le.trans h_loc_13168)⟩

theorem LocalPolynomialData.PolynomialBaseCompatibility.auxiliary_index_card_le (hG : Num_100 G) (hs : s.UniformBasisBound b) (hd : d ≤ b) {V : LocalHeightFamily hT s d Ω}
    (hV : V.UniformBasisBound b) {c : PivotPairData s ψ φ} (hc : c.UniformBasisBound b) {o : Ω} {U q : ℕ} {t : WeightedBranchData s ψ φ (V.X o).F}
    (ht : (V.C o).PolynomialBaseCompatibility c (V.f o) U q t) (hU : (field_weight_filtration (V.X o).F (V.J o)).size (U : (V.X o).F) ≤ b)
    (hq : (field_weight_filtration (V.X o).F (V.J o)).size (q : (V.X o).F) ≤ b) :
    t.classes.UniformBasisBound (weighted_degree_filtration_3 _) (jump_1^[7] G b) ∧
      (∀ f, ∀ z ∈ t.relation_generator_set c (.inr f), (field_weight_filtration (V.X o).F (V.J o)).size z ≤ jump_1^[7] G b) ∧
      ∀ f, (field_weight_filtration (V.X o).F (V.J o)).size (t.encard_ge_of_short_vector c f) ≤ jump_1^[7] G b := by
  set ν := field_weight_filtration (V.X o).F (V.J o) with hν
  have hH : Num_100 (jump_1^[6] G) := hG.prime_power_window_iterate_jump_1 6
  have h_mem_1918 : ν.size (q : (V.X o).F)⁻¹ ≤ b := by rw [hν, filtration_size_inv]; exact hq
  have h_le_8493 : b ≤ (jump_1^[6] G)^[5] b := hH.hei_100 5 le_rfl
  have h_loc_11017 : ∀ f η, (t.classes.table f η).UniformBasisBound ν ((jump_1^[6] G)^[6] b) := fun f η =>
    (LocalHeightFamily.UniformBasisBound.exists_bounded_power_expansion hG (hs.mono h_le_8493) (hd.trans h_le_8493) (hV.mono h_le_8493) o η
      (fun j => PivotPairData.polynomial_index_size_bound hH hs hc hq h_mem_1918 f j) (ht.canonical f η)).mono
      (hG.le_iterate_jump_succ le_rfl le_rfl)
  have h_loc_18716 : ∀ f, ν.size (t.small c f) ≤ (jump_1^[6] G)^[0] b := fun f => by
    rw [WeightedBranchData.small]
    split_ifs
    · rw [ht.U_eq]; exact hU
    · rw [ht.base_eq_inv, hν, filtration_size_inv]; exact hU
  have h_le_2675 : ∀ f, ν.size (t.polynomial_component c f) ≤ (jump_1^[6] G)^[0] b := fun f => by
    rw [WeightedBranchData.polynomial_component]
    split_ifs
    · rw [ht.base_eq_inv, hν, filtration_size_inv]; exact hU
    · rw [ht.U_eq]; exact hU
  have h_loc_7370 : ∀ f, ν.size (t.base.computable_inv ^ c.ε f) ≤ (jump_1^[6] G)^[2] b := fun f => by
    rw [ht.base_value_eq_inv]
    exact ν.pow_le_span_bounded_monomials hH (hH.hei_100 1 h_mem_1918) ((c.epsilon_le_one_div_hundred f).trans (hH.one_le_log_norm_discr_sum (i := 0)))
  have ha : ∀ k, ν.size ((V.C o).a k) ≤ (jump_1^[6] G)^[0] b := fun k => hV.uniform_basis_bound.value o k
  have shear_error_le_max : ∀ f j k, ν.size (t.part f j k) ≤ (jump_1^[6] G)^[3] b := fun f j k => by
    rw [ht.abs_eq_of_prime_dvd, two_variable_power_term]
    refine (size_div_le _ _).trans (hH.lev_100 ?_ ?_)
    · exact ν.mat_101 hH (ν.functional_sub_le_of_replacement hH (ha k) (ha j)) (ν.pow_le_span_bounded_monomials hH (h_loc_18716 f) (hc.raise f j k))
    · exact hH.up (ν.pow_le_span_bounded_monomials hH (h_loc_18716 f) (hc.lower f j k)) (by omega)
  refine ⟨⟨fun f j => weighted_size_le _, fun f η => (h_loc_11017 f η).residue_degree_eq_finrank_of_surjective.mono (hG.le_jump_succ_of_le_iterate (by norm_num) le_rfl)⟩,
    fun f z hz => hG.le_jump_succ_of_le_iterate (n := 8) (by norm_num) ?_, fun f => hG.le_jump_succ_of_le_iterate (n := 8) (by norm_num) ?_⟩
  · rcases hz with rfl | ((((rfl | hz) | ⟨r, hr, rfl⟩) | ⟨⟨j, k⟩, rfl⟩) | ⟨⟨j, k⟩, rfl⟩)
    · exact hH.up (h_loc_18716 f) (by omega)
    · exact hH.up (h_loc_7370 f) (by omega)
    · obtain ⟨η, hz⟩ := Set.mem_iUnion.1 hz
      obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
      exact AdjoinedPolynomialFamily.size_le_iterated_basis_bound hH (h_loc_11017 f η) hz
    · have hinv := eq_inv_of_mul_eq_one_right (ht.associated_ring_ideal_property.polynomial_condition_of_genus_bound.branch.inverse _ _ (c.ne_of_mem f r hr))
      have wed_100 : ∀ k, ν.size (t.base.value_1 k) ≤ (jump_1^[6] G)^[0] b := fun k => by
        rw [ht.associated_ring_ideal_property.value]; exact ha k
      rw [BranchCoordinateData.tangent_minor_cross_identity, hinv]
      refine hH.up (ν.mat_101 hH (ν.functional_sub_le_of_replacement hH (wed_100 _) (wed_100 _)) ?_) (by omega)
      rw [hν, filtration_size_inv]
      exact ν.functional_sub_le_of_replacement hH (wed_100 _) (wed_100 _)
    · exact hH.up (shear_error_le_max f j k) (by omega)
    · show ν.size (t.size_le_3 f j k) ≤ _
      rw [ht.quotient_eq_small_div_part]
      exact hH.up ((size_div_le _ _).trans (hH.lev_100 (hH.up (h_loc_18716 f) (by omega)) (shear_error_le_max f j k)))
        (by omega)
  · rcases f with p | f
    · show ν.size t.base.size_le_2 ≤ _
      rw [ht.base_eq_inv, hν, filtration_size_inv]
      exact hH.hei_100 8 hU
    · exact hH.up (ν.mat_101 hH (hH.up (h_le_2675 f) (by omega)) (h_loc_7370 f)) (by omega)

end w_arith.scalar_extension_condition_1
