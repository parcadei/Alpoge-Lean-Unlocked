import P.ExistsFractionOfAdjoinEq_M35993
import P.SqLeSumNormPowSq_M72650
import P.DifferentialHeightData_M51859
import P.CompactChartedSpace_M76347
import P.IntegralMatrixHypotheses_M07660
import P.FlatConditionTranspose_M75895

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix Polynomial growth_subalgebra
open IntegralValuations_3 (NumberFieldApproximationData)
section
variable {n : ℕ} {Lt : IntegralLieBracket n} {F : Type} [Field F] [CharZero F]
theorem mem_of_smul_closed {h : complex_coordinate_condition n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) (N : Submodule F (complex_coordinate_condition n F))
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → x ∈ N) (x : complex_coordinate_condition n F) : x ∈ N := by
  obtain ⟨t, z⟩ := z
  refine PolynomialMatrices_3.is_unit_of_specialized_block_matrix (L := Lt) (s := t) (O := {h}) (fun a m => ?_) (fun a m b m' => ?_) N
    (fun χ x w => k _ x (w h (Finset.mem_singleton_self h))) x
  · rw [Finset.mem_singleton.1 m, PolynomialMatrices_3.complex_scalar_tuple_condition, ← z, ← aeval_map_algebraMap F _ (∏ i ∈ t, (X - C i : ℤ[X])), Lagrange.nodal_eq,
      Polynomial.map_prod]
    simp
  · rw [Finset.mem_singleton.1 m, Finset.mem_singleton.1 m', L.ad_mul_vec_self_1]
    simp
theorem matrix_ext_on_ad_eigenspaces {h : complex_coordinate_condition n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) {A B : transform_compatible n F}
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → A *ᵥ x = B *ᵥ x) : A = B :=
  mulVec_injective (funext (mem_of_smul_closed z (LinearMap.eqLocus A.mulVecLin B.mulVecLin) k))
theorem fixed_of_padic_approximation (u : (scaled_mul_mem_filtration Lt ℚ).det ≠ 0) {y : transform_compatible n F} (a : Lie.ProductFieldAutomorphism Lt y) {z : complex_coordinate_condition n F} (c : Commute y (ad Lt F z)) : y *ᵥ z = z :=
  sub_eq_zero.1 (coordinate_relation_set.ad_int_cast_real (trace_form_det_ne_zero_of_rat u) (by rw [L.ad_sub_1, a.1.mul_right_cancel ((a.2 z).symm.trans c.eq), sub_self]))
theorem graded_commutator_criterion {E y : transform_compatible n F} (d : Fin n → ℤ) (h : (diagonal fun a => (d a : F)) * E - E * (diagonal fun a => (d a : F)) = (2 : F) • E)
    (A : ∀ x (k : ℤ), k < 0 → Commute x E → (diagonal fun a => (d a : F)) * x - x * (diagonal fun a => (d a : F)) = (k : F) • x → x = 0)
    (c : Commute y E) (a b) (lt : d a < d b) : y a b = 0 := by
  have h1 : ∀ a b, E a b = 0 ∨ d a = d b + 2 := fun a b => or_iff_not_imp_left.2 fun z => by
    have := congrFun (congrFun h a) b
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (E a b), ← sub_mul] at this
    exact_mod_cast eq_add_of_sub_eq' (mul_right_cancel₀ z this)
  have := A (.of fun i j => if d i - d j = d a - d b then y i j else 0) _ (sub_neg.2 lt) (Matrix.ext fun i j => by
    have e := congrFun (congrFun c.eq i) j
    simp only [Matrix.mul_apply, of_apply] at e ⊢
    by_cases f : d i - d j = d a - d b + 2
    · refine (Finset.sum_congr rfl fun l _ => ?_).trans (e.trans (Finset.sum_congr rfl fun l _ => ?_))
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).trans (Finset.sum_eq_zero fun l _ => ?_).symm
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), zero_mul]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), mul_zero]) (Matrix.ext fun i j => by
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply]
    split_ifs with f
    · rw [← f, Int.cast_sub, smul_eq_mul]
      ring
    · simp)
  simpa using congrFun (congrFun this a) b
theorem is_unit_nat_cast_of_inv_mem (A : Subring F) {m : ℕ} (h0 : m ≠ 0) (h : (m : F)⁻¹ ∈ A) : IsUnit (m : A) :=
  IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0)))
omit [CharZero F] in
theorem automorphism_of_map {F' : Type} [Field F'] (f : F →+* F') {g : transform_compatible n F} (h : Lie.ProductFieldAutomorphism Lt (g.map f)) : Lie.ProductFieldAutomorphism Lt g := by
  have e : ∀ x, (ad Lt F x).map f = ad Lt F' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  refine ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 h.1).ne_zero ?_),
    fun x => Matrix.map_injective f.injective ?_⟩
  · exact (f.map_det g).symm.trans (by rw [z, map_zero])
  · simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ x) = g.map f *ᵥ f ∘ x from funext (RingHom.map_mulVec f g _)]
    exact h.2 _
omit [CharZero F] in
theorem rel_101.map {F' : Type} [Field F'] (f : F →+* F') {g : transform_compatible n F} (h : rel_101 g) : rel_101 (g.map f) := by
  refine (Separable.map (f := f) h).of_dvd (minpoly.dvd _ _ ?_)
  rw [show g.map f = f.mapMatrix g from rfl, ← map_aeval_eq_aeval_map (RingHom.ext fun a => (diagonal_map (map_zero f)).symm),
    minpoly.aeval, map_zero]
variable {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : transform_compatible n F}
omit [CharZero F] in
theorem ring_bifiltration_diagonal (d : Fin n → F) : RingBifiltration H ν (diagonal d) := complex_eigenspace_factorization.2 (blockTriangular_diagonal d)
theorem bifiltration_iff_displacement_condition (σ : Std H) {A : Subring F} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) (h : g ∈ bounded_lattice_pairs_of_mem H Λ A ρ) : RingBifiltration H ν g :=
  fun i j a => ((exists_of_even_theta_bounds σ F).unipotent_le_weight_submonoid (C := ⟨⟨{v | 0 ≤ v ⬝ᵥ ν}, fun {x y} (a : 0 ≤ x ⬝ᵥ ν) (b : 0 ≤ y ⬝ᵥ ν) =>
    show 0 ≤ (x + y) ⬝ᵥ ν by rw [add_dotProduct]; exact add_nonneg a b⟩,
    (zero_dotProduct ν).ge⟩) (fun i _ b => r i b.2) h).2 i j fun b => a.not_ge (sub_nonneg.1 (LE.le.trans_eq b (sub_dotProduct _ _ ν)))
theorem exists_conjugate_positive_weight_support (δ : binary_lie_comparison_property.SeparatedWeightBounds H O.toSubring) (a : Lie.ProductFieldAutomorphism H.L g) (exists_bezout_on_zero_locus : ¬ rel_101 g) : ∃ k ∈ G H ⊤ O.toSubring, ∃ ν, ∃ z ≠ 0,
    (∀ y, Commute y g → RingBifiltration H ν (k * y * k⁻¹)) ∧ (∀ i, (k *ᵥ z) i ≠ 0 → 0 < H.wt i ⬝ᵥ ν) ∧
    ∀ y, Lie.ProductFieldAutomorphism H.L y → Commute y g → y *ᵥ z = z := by
  have σ := δ.exists_uniformization_lattice
  have u := (exists_of_even_theta_bounds σ ℚ).scaled_mul_mem_filtration.ne_zero
  obtain ⟨s, z, h, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -, -, -, -, tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924⟩ := exists_ad_weight_two_nilpotent_pair u a
  obtain ⟨_, -, nil⟩ := field_module_condition_1 _ _ H σ
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, ν, mul_106⟩ := nil ⊤ F h (eq_top_iff.2 fun x _ => mem_of_smul_closed derivation_coordinate_eq_sum _ (fun i x b =>
    Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.2 b)) x)
  rw [canonical_order_change_frame two_ne_zero.isUnit] at shifted_commutator_sandwich_eq_zero
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  obtain ⟨v, v1, t, t1, k₀, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, e⟩ := δ.exists_adjoint_orbit_coordinates (fun a b _ => r1 a b) shifted_commutator_sandwich_eq_zero
  obtain ⟨-, ist_101, ite_101⟩ := inv_mem_and_mul_inv σ shifted_commutator_sandwich_eq_zero
  have hm := ((exists_of_even_theta_bounds σ F).product_automorphism_of_fixed_vectors shifted_commutator_sandwich_eq_zero).2
  have f : RingBifiltration H ν (v * t) := (bifiltration_iff_displacement_condition σ r2 v1).mul (let ⟨d, b⟩ := exists_diagonal_of_mem t1; b ▸ ring_bifiltration_diagonal d)
  have paired_splitting_comparison : IsUnit (v * t) := isUnit_of_mul_isUnit_left (e ▸ is_unit_of_mem_growth_group σ shifted_commutator_sandwich_eq_zero)
  have e0 : k₀ = (v * t)⁻¹ * k := by rw [e, ← Matrix.mul_assoc, (matrix_local_condition_inv paired_splitting_comparison).2, Matrix.one_mul]
  have e1 : ad H.L F (k *ᵥ h) *ᵥ k *ᵥ z = (2 : F) • k *ᵥ z := by rw [← L.SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion hm, deriv_eq_sub_base_value, mulVec_smul]
  have e2 : ∀ x, exists_alg_equiv_of_fixed_values ite_101 ist_101 (ad H.L F (k *ᵥ x)) = ad H.L F x := fun x => by
    rw [show exists_alg_equiv_of_fixed_values ite_101 ist_101 _ = k⁻¹ * _ * k from rfl, Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, ite_101, Matrix.one_mul]
  refine ⟨k₀, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ν, z, mt tensor_valuation_bound exists_bezout_on_zero_locus, fun y c => ?_, fun i b => ?_, fun y b c => fixed_of_padic_approximation u b (coordinate_ratio_bound y c)⟩
  · rw [show k₀⁻¹ = k⁻¹ * (v * t) from inv_eq_left_inv (by rw [Matrix.mul_assoc, ← e, ite_101]), e0, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ k, Matrix.mul_assoc _ _ k⁻¹]
    refine ((f.exi_104 paired_splitting_comparison).mul (graded_commutator_criterion (E := ad H.L F (k *ᵥ z)) _ (by rw [← mul_106, ← L.ad_mul_vec_eq_commutator, e1, L.ad_smul_of_comm_ring]) (fun x c c0 b d => ?_)
      (L.SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq hm ist_101 z ▸ (coordinate_ratio_bound y c).map (exists_alg_equiv_of_fixed_values ist_101 ite_101)))).mul f
    have := h_loc_22924 (exists_alg_equiv_of_fixed_values ite_101 ist_101 x) c c0 (e2 z ▸ b.map _) (by
      rw [← e2 h, ← map_mul, ← map_mul, ← map_sub, mul_106, d, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])
    rw [← Matrix.one_mul x, ← Matrix.mul_one (1 * x), ← ist_101, Matrix.mul_assoc k, ← Matrix.mul_assoc _ k, Matrix.mul_assoc k,
      show k⁻¹ * x * k = 0 from this, Matrix.mul_zero, Matrix.zero_mul]
  · rw [e0, ← mulVec_mulVec, mulVec, dotProduct] at b
    obtain ⟨j, -, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
    have := congrFun e1 j
    rw [mul_106, mulVec_diagonal] at this
    have h2 : H.wt j ⬝ᵥ ν = 2 := by exact_mod_cast mul_right_cancel₀ (right_ne_zero_of_mul b) this
    have := mt (f.exi_104 paired_splitting_comparison i j) (left_ne_zero_of_mul b)
    omega
theorem root_pairing_integrality (δ : binary_lie_comparison_property.SeparatedWeightBounds H O.toSubring) (h : ϖ.1 ∈ O.toSubring) (a : g ∈ G H Λ O.toSubring) (f : RingBifiltration H ν g) :
    H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * g * H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ ∈ G H Λ O.toSubring := δ.int
  (mul_mem (mul_mem (mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_top _ _)) (growth_subalgebra_mono_1 le_rfl le_top a)) (mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_top _ _))) fun i j => by
    rw [multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, diagonal_mul]
    by_cases b : H.wt i ⬝ᵥ ν < H.wt j ⬝ᵥ ν
    · rw [f i j b, mul_zero, zero_mul]
      exact zero_mem _
    · rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
      exact mul_mem (binary_lie_comparison_property.nonnegative_zpow_mem h (by rw [dotProduct_neg]; omega)) (matrix_entry_mem_1 δ.two a i j)
theorem exists_uniform_correspondence_bound_1 {A : Subring F} [IsLocalRing A] (γ : SeparatedWeightHypotheses H A) (δ : binary_lie_comparison_property.SeparatedWeightBounds H A) (h : ϖ.1 ∈ A)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : NumberFieldApproximationData H Λ A ϖ μ g) :
    ∃ μ', growth_subalgebra.RationalAndLocalMatrixData H Λ μ μ' ∧ ∃ k ∈ G H Λ A, RingBifiltration H ν k ∧ ∃ k' ∈ G H Λ A, g = k * H.exists_uniform_valuation_bound_of_is_algebraic μ' ϖ * k' := by
  obtain ⟨_, com_109, k', mul_106, rfl⟩ := hg
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, rfl⟩ := binary_lie_comparison_property.exists_subring_matrix_lift γ.two com_109
  obtain ⟨ρ, r1, r2, -⟩ := γ.exists_uniformization_lattice.refine ν
  obtain ⟨η, e1, e2, -⟩ := γ.exists_uniformization_lattice.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, mul_vec_eq_zero_of_det_ne_zero⟩, y, mixed_anticommutator_eq_scaled_delta, v, v1, y2, rfl⟩ := γ.exists_residue_kernel_factorization δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) shifted_commutator_sandwich_eq_zero
  obtain ⟨μ', hμ⟩ := binary_lie_comparison_property.exists_dual_coordinate_expansion w μ
  obtain ⟨-, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := mem_intertwining_set_iff.1 (mul_mem (Submonoid.mem_comap.1 (γ.local_bound_matrix_image δ (IsLocalRing.residue A) (M := (CompactChartedSpace H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (map_matrix_generator A.subtype γ.two i c ▸ root_element_mem_chart a b c.2 (by
      have := mul_mem (binary_lie_comparison_property.nonnegative_zpow_mem h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => growth_le_chart_bound (binary_lie_comparison_property.map_mem_generated_group γ.two (mem_group_of_mem_torus a))) mixed_anticommutator_eq_scaled_delta y2)) (valued_subfield_le_chart h e2 (binary_lie_comparison_property.subtype_map_matrix_mem γ.two v1)))
  refine ⟨μ', ⟨_, mul_vec_eq_zero_of_det_ne_zero, hμ⟩, _, mem_group_of_mem_valued_subfield (binary_lie_comparison_property.subtype_map_matrix_mem γ.two u1), bifiltration_iff_displacement_condition γ.exists_uniformization_lattice r2 (binary_lie_comparison_property.subtype_map_matrix_mem γ.two u1), _,
    mul_mem (mul_mem (binary_lie_comparison_property.map_mem_generated_group γ.two s1) map_zeta_ratio_inv_action) mul_106, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), determinant_product_equations_of_fintype, ← mul_assoc, mul_assoc _ _ (H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ),
    (rational_adjoint_span_map A.subtype s2).exists_uniform_valuation_bound_of_is_algebraic hμ]
  simp only [mul_assoc]
theorem approximation_data_of_weight_conjugation (γ : SeparatedWeightHypotheses H O.toSubring) (δ : binary_lie_comparison_property.SeparatedWeightBounds H O.toSubring) (d : is_valuation_uniformizer O ϖ) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1)
    (w : NumberFieldApproximationData H Λ O.toSubring ϖ μ g) (f : RingBifiltration H ν g) : NumberFieldApproximationData H Λ O.toSubring ϖ μ (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * g * H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ) := by
  obtain ⟨-, h, d⟩ := d
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨μ', c, k, shifted_commutator_sandwich_eq_zero, mul_106, k', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, rfl⟩ := exists_uniform_correspondence_bound_1 γ δ h (fun a b => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (d.le b)
    exact (Units.inv_mul_cancel_left ϖ r.1).symm ▸ r.2) m ν w
  obtain ⟨s, s1, s2⟩ := γ.exists_weight_intertwiner c
  have f' := RingBifiltration.mul (g := H.exists_uniform_valuation_bound_of_is_algebraic (-μ') ϖ) (ring_bifiltration_diagonal _) ((mul_106.exi_104 (is_unit_of_mem_growth_group γ.exists_uniformization_lattice shifted_commutator_sandwich_eq_zero)).mul f)
  rw [← Matrix.mul_assoc k⁻¹, ← Matrix.mul_assoc k⁻¹, (inv_mem_and_mul_inv γ.exists_uniformization_lattice shifted_commutator_sandwich_eq_zero).2.2, Matrix.one_mul, ← Matrix.mul_assoc, weight_neg_mul_weight,
    Matrix.one_mul] at f'
  refine ⟨_, mul_mem (root_pairing_integrality δ h shifted_commutator_sandwich_eq_zero mul_106) s1, _, mul_mem (inv_mem_and_mul_inv γ.exists_uniformization_lattice s1).1 (root_pairing_integrality δ h ad_mul_vec_eq_inclusion_mul_ad_mul_projection f'), ?_⟩
  rw [Matrix.mul_assoc _ s, s2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s, (inv_mem_and_mul_inv γ.exists_uniformization_lattice s1).2.1, Matrix.one_mul, ← Matrix.mul_assoc _ (H.exists_uniform_valuation_bound_of_is_algebraic μ' ϖ) (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * _), matrix_pow_prod_add_single,
    ← Matrix.mul_assoc _ (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ), matrix_pow_prod_add_single, neg_add_cancel_comm]
end
theorem Loc.S.exists_base_coordinates_of_galois_stable_line {p n : ℕ} {e : Loc p} {M : transform_compatible n e.K} (s : e.S M) {w : complex_coordinate_condition n e.K} (h : M *ᵥ w = w) : w = 0 := funext fun i => by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (w k)) ⟨i, Finset.mem_univ i⟩
  by_contra h0
  have h2 : 0 < e.w.V.valuation (w k) := ((Valuation.pos_iff _).2 fun z => h0 (Subtype.ext z)).trans_le (hk i (Finset.mem_univ _))
  refine (congrArg (fun x : e.K => e.w.V.valuation x) (congrFun h k)).not_lt ?_
  rw [mulVec, dotProduct, AddSubmonoidClass.coe_finset_sum]
  exact Valuation.map_sum_lt _ h2.ne' fun l _ => (e.w.V.valuation.map_mul _ _).trans_lt
    ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.weight_lt_of_boundary_bound.2 (s k l))))
def exists_separated_fixed_matrix_sequence : Prop := embedding_family_condition fun e _ => ∀ x b j : transform_compatible e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.SiegelGeometryCoreHypotheses ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ rel_101 x → ∃ h : ℕ → transform_compatible e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.SiegelGeometryCoreHypotheses ⊤ e.μ b (h i) ∧ e.transform_relation (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.transform_relation (h i) (g * h i')
theorem support_bound_of_total_degree_le (exists_bounded_degree_coefficients : automorphic_norm_condition_1) : exists_separated_fixed_matrix_sequence := fun s => by
  obtain ⟨c, c0, exists_factorial_unit_threshold_of_std⟩ := s.hH.1.exists_factorial_unit_threshold_of_std
  refine ⟨c, c0, fun p e eval_sum_smul_basis hc x b j x1 deformed_anticommutator blm_100 deriv_eq_sub_base_value def_100 tensor_valuation_bound filtration_height_data derivation_coordinate_eq_sum exists_bezout_on_zero_locus => ?_⟩
  subst eval_sum_smul_basis
  have σ := e.hH.1
  have exists_monic_division_degree_bound := (exists_bounded_degree_coefficients.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := exists_monic_division_degree_bound.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : transform_compatible e.s.N e.K, y.map e.σ = y → ∃ y₀ : transform_compatible e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : transform_compatible e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.exists_fixed_tripotent_of_idempotent (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := exists_factorial_unit_threshold_of_std c le_rfl _ (is_unit_nat_cast_of_inv_mem e.W.toSubring c.factorial_ne_zero ((e.valuation_le_pow_of_mem_pow _).2 u))
  obtain ⟨x, rfl⟩ := up x deformed_anticommutator
  obtain ⟨k₀, com_109, ν, z, z0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_conjugate_positive_weight_support (O := e.W.comap F.subtype) (exists_factorial_unit_threshold_of_std c le_rfl _ (is_unit_nat_cast_of_inv_mem
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.valuation_le_pow_of_mem_pow _).2 u))).2 (automorphism_of_map _ ((exists_of_even_theta_bounds σ _).product_automorphism_of_fixed_vectors x1)) (mt (rel_101.map _) exists_bezout_on_zero_locus)
  have shifted_commutator_sandwich_eq_zero : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := map_mem_growth_subalgebra two_ne_zero.isUnit _ (fun _ h => h) com_109
  have mul_106 : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have bracket_quadratic_form_le : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      RingBifiltration e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (is_unit_of_mem_growth_group σ com_109), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have definable_formula_exists_arrays : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at shifted_commutator_sandwich_eq_zero mul_106 bracket_quadratic_form_le definable_formula_exists_arrays
  obtain ⟨i0, ist_101, ite_101⟩ := inv_mem_and_mul_inv σ shifted_commutator_sandwich_eq_zero
  have exists_uniform_adjoint_residual_bound : ∀ ν, k⁻¹ * e.H.exists_uniform_valuation_bound_of_is_algebraic (-ν) e.ϖ * (e.H.exists_uniform_valuation_bound_of_is_algebraic ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, weight_neg_mul_weight, Matrix.one_mul, ite_101]
  have hσ : ∀ ν, (k⁻¹ * e.H.exists_uniform_valuation_bound_of_is_algebraic ν e.ϖ).map e.σ = k⁻¹ * e.H.exists_uniform_valuation_bound_of_is_algebraic ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (is_unit_of_mem_growth_group σ shifted_commutator_sandwich_eq_zero) e.σ.toRingHom).trans (congrArg _ mul_106)) ((map_end_pow_apply e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.exists_uniform_valuation_bound_of_is_algebraic (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (growth_subalgebra_mono_1 le_rfl le_top i0) (mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_top _ _)), ?_⟩,
    ⟨_, root_pairing_integrality δ hϖ (mul_mem (mul_mem shifted_commutator_sandwich_eq_zero derivation_coordinate_eq_sum) i0) (bracket_quadratic_form_le i j deriv_eq_sub_base_value tensor_valuation_bound), ?_⟩, fun i' lt g g1 g2 lift_compatibility_of_intertwining ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := filtration_height_data
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := approximation_data_of_weight_conjugation (μ := e.μ) γ δ exists_monic_division_degree_bound (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem shifted_commutator_sandwich_eq_zero a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (bracket_quadratic_form_le i b blm_100 def_100)
    rw [hσ, inv_eq_right_inv (exists_uniform_adjoint_residual_bound _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← exists_uniform_adjoint_residual_bound ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [projection_eq_of_bracket_eq_zero g (automorphism_of_map _ ((exists_of_even_theta_bounds σ _).product_automorphism_of_fixed_vectors g1)) (cm lift_compatibility_of_intertwining)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.exists_uniform_valuation_bound_of_is_algebraic ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.exists_uniform_valuation_bound_of_is_algebraic (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (definable_formula_exists_arrays a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.exists_base_coordinates_of_galois_stable_line (Loc.S.mul (matrix_entry_mem_1 δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.weight_lt_of_boundary_bound.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.exists_uniform_valuation_bound_of_is_algebraic ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), exists_uniform_adjoint_residual_bound, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← exists_uniform_adjoint_residual_bound ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]

end finite_scale_index.RankedValueSpace
