import P.ExistsBoundAfterMatrixMap_M37597
import P.ExistsBoundedCounterexampleCondition_M38479
import P.ExistsMonicDivisionDegreeBound_M96689
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' : Fin l → ℤ} {Λ : IntegralLieBracketBasis l}

theorem InvariantPolynomialCorrespondence.weight_orthogonality_symm (c : InvariantPolynomialCorrespondence H i j m ν) (c' : InvariantPolynomialCorrespondence H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 0) : H.wt i ⬝ᵥ ν' = 0 := by
  have a := c.weight_pairing_identity ν'
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, c'.weight_pairing_identity, h, mul_zero] at a
  exact (mul_eq_zero.1 a.symm).resolve_left c.localized_indicator_weight_sub_eq.ne'
theorem Std.exists_bounded_integral_realization (σ : Std H) (c : InvariantPolynomialCorrespondence H i j m ν) (c' : InvariantPolynomialCorrespondence H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 2) (h' : H.wt i ⬝ᵥ ν' = 2) : i' = i := by
  obtain ⟨a, e⟩ := (σ.exists_basis_with_residue_control c ⟨i', rfl⟩ (by omega)).1
  refine H.one _ _ (sub_eq_zero.1 (e ▸ by_contra fun z => ?_)) c'.specialize_at_vanishing_parameter
  obtain ⟨_, _, η, d⟩ := σ.lie_compatible_of_orthogonal_splitting z
  have := d.two
  rw [e, sub_dotProduct, c.weight_orthogonality_symm d (by rw [e, sub_dotProduct, h, c.two, sub_self]),
    c'.weight_orthogonality_symm d (by rw [e, sub_dotProduct, h', c'.two, sub_self])] at this
  omega
theorem Std.exists_primitive_residue_multiple (σ : Std H) (hi : H.wt i ≠ 0) : ∃ η, H.wt i ⬝ᵥ η = 1 := by
  have r := binary_lie_comparison_property.bounded_product_of_standard (Λ := ⊤) σ
  have nn : ∀ {a}, AlgebraicCoordinateData H 1 ⊤ (H.wt a) → 0 ≤ H.wt a := fun {a} h =>
    (σ.base.2 a).resolve_right fun c => h.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
  have k := fun v => σ.arithmetic_projector_induction r (v := v) (p := fun v => ∃ η, v ⬝ᵥ η = 1) (fun v s => by
    obtain ⟨a, rfl⟩ := s.1.1
    obtain ⟨_, _, η, d⟩ := σ.lie_compatible_of_orthogonal_splitting s.1.eval_ne_zero_iff_eventually
    obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => 0) (g := fun t => H.wt a t * η t) (s := Finset.univ)
      (by rw [Finset.sum_const_zero]; exact two_pos.trans_eq d.two.symm)
    have h1 := pos_of_mul_pos_left ht
    have h2 := pos_of_mul_pos_right ht (nn s.1 t)
    refine ⟨Pi.single t 1, by_contra fun z => s.2 (Pi.single t 1) (-(Pi.single t 1 - H.wt a)) ⟨σ.base.1 t, trivial, by simp⟩
      ⟨σ.neg_mem_weight_range (σ.exists_basis_with_residue_control d (σ.base.1 t) (by simpa using h2)).1, trivial, binary_lie_comparison_property.dot_one_pos_of_nonneg (fun u => ?_) fun e => z (by
        simp [← sub_eq_zero.1 (neg_eq_zero.1 e)])⟩ (by abel)⟩
    by_cases f : u = t
    · simpa [f] using Int.add_one_le_of_lt (h1 h2.le)
    · simpa [f] using nn s.1 u) fun i j m ν c _ v _ ⟨η, h⟩ => (exists_nondegenerate_fractional_functional (cusp_norm_bounds (H.wt i) ν) η).imp fun _ e => by rw [← e, c.commute_or_bounded_common_multiple, h]
  exact (σ.exi_200 r ⟨i, rfl⟩ trivial hi).elim (k _) fun a => let ⟨η, h⟩ := k _ a; ⟨-η, by simpa using h⟩
theorem root_matrix_fixes_basis_vector (i) (a : R) : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by
  simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, ad_single_mul_vec_self, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem inverse_mem_finite_submonoid {M : Type} [Monoid M] [Finite M] {S : Submonoid M} {a b : M} (h : a ∈ S) (e : a * b = 1) (e' : b * a = 1) : b ∈ S :=
  (Submonoid.powers_le (P := S.comap (Units.coeHom M)) (n := ⟨a, b, e, e'⟩)).2 h
    (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers _)))
variable (i j) in
def mul_vec_mem_ideal (r : R) (h : complex_coordinate_condition n R) (M : transform_compatible 2 R) : complex_coordinate_condition n R := M 0 1 • Pi.single i 1 + (M 1 0 * r) • Pi.single j 1 + (M 0 0 - M 1 1) • h
variable (i j) in
def CanonicalAnticommutationRelations (r : R) (h : complex_coordinate_condition n R) : Submonoid (GL (Fin 2) R × transform_compatible n R) where
  carrier := {a | ∀ M, a.2 *ᵥ mul_vec_mem_ideal i j r h M = mul_vec_mem_ideal i j r h (a.1.1 * M * a.1⁻¹.1)}
  one_mem' := fun M => by simp
  mul_mem' := fun a b M => by simp [← mulVec_mulVec, a _, b _, mul_assoc]
variable {F k : Type} [Field F] [Field k] {g : transform_compatible n F} (γ : SeparatedWeightHypotheses H F) (δ : SeparatedWeightBounds H F) (c : InvariantPolynomialCorrespondence H i j m ν)
  (hΛ : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ Λ ↔ a = i ∨ a = j))
include γ δ c hΛ
theorem SeparatedWeightHypotheses.exists_extension_matrix_data (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) : ∃ t ∈ T H ⊤, ∃ a, g = t * x H i a := by
  have zero_free_polydisc_iff_ring_bifiltration : ∀ {a}, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → a = i := fun {a} p q =>
    ((hΛ a (binary_lie_comparison_property.weight_ne_zero_of_dot_ne_zero q.ne')).1 p).resolve_right fun f => by rw [f, c.deriv_eq_sub_base_value] at q; omega
  have r : BoundedProductRing H Λ ν := fun a p q => ((hΛ a p).1 q).elim (fun f => by rw [f, c.two]; omega) fun f => by rw [f, c.deriv_eq_sub_base_value]; omega
  have up : ∀ {u : transform_compatible n F}, u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν → ∃ a, u = x H i a := binary_lie_comparison_property.unipotent_induction (P := fun u => ∃ a, u = x H i a) ⟨0, (root_element_zero i).symm⟩
    (fun a _ p b _ => ⟨b, by rw [zero_free_polydisc_iff_ring_bifiltration p.1 p.2]⟩) (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, γ.root_subgroup_add c.specialize_at_vanishing_parameter a b⟩)
  obtain ⟨u, u1, s, ⟨s1, w, s2, mul_vec_eq_zero_of_det_ne_zero⟩, v, v1, f⟩ := γ.exists_double_coset_factorization r r hg
  obtain ⟨a, rfl⟩ := up u1
  obtain ⟨b, rfl⟩ := up v1
  obtain ⟨s', -, determinant_product_equations_of_pos, -⟩ := γ.exists_right_inverse_mem s1
  have h1 := congrArg (x H i (-a) *ᵥ ·) (binary_lie_comparison_property.homogeneous_gradient_estimate e)
  simp only [mulVec_smul, root_matrix_fixes_basis_vector] at h1
  rw [mulVec_mulVec, show x H i (-a) * g = s * x H i b by
    rw [f, ← mul_assoc, ← mul_assoc, γ.root_subgroup_add c.specialize_at_vanishing_parameter, neg_add_cancel, root_element_zero, one_mul], ← mulVec_mulVec, root_matrix_fixes_basis_vector] at h1
  obtain ⟨z, hz⟩ := binary_lie_comparison_property.exists_ne_zero_in_column determinant_product_equations_of_pos i
  obtain rfl : z = i := by_contra fun q => hz (by simpa [q] using congrFun h1 z)
  have tez_100 := γ.exists_uniformization_lattice.positive_system_stabilizer_trivial r mul_vec_eq_zero_of_det_ne_zero fun v p => by
    obtain ⟨y, rfl⟩ := p.1
    obtain rfl := zero_free_polydisc_iff_ring_bifiltration p.2.1 p.2.2
    exact (not_not.1 (mt (s2 y y) hz) : _ = zpow_mul_mem_padic_int_iff w _) ▸ p
  obtain ⟨y, -, rfl⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 (δ.tor (A := ⊤) (γ.generated_le_weight_submonoid s1).1 determinant_product_equations_of_pos
    (fun p q t => s2 p q fun o => t (sub_eq_zero.2 (o.trans (LinearMap.congr_fun tez_100 _)))) fun _ => trivial)
  exact ⟨_, binary_lie_comparison_property.unit_parameter_mem_torus y, _, by rw [f, binary_lie_comparison_property.fixed_space_root_matrix_relation, mul_assoc, γ.root_subgroup_add c.specialize_at_vanishing_parameter]⟩
theorem SeparatedWeightHypotheses.ev (χ : F →+* k) (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) {v : complex_coordinate_condition n k} {z : k} (v0 : v ≠ 0) (h : χ.mapMatrix g *ᵥ v = z • v) :
    ∃ y : Fˣ, χ y = z := by
  obtain ⟨_, t, a, rfl⟩ := γ.exists_extension_matrix_data δ c hΛ hg e
  obtain ⟨y, -, rfl⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 t
  obtain ⟨b, evr_100, blm_100⟩ := Set.exists_min_image {b | v b ≠ 0} (fun b => H.wt b ⬝ᵥ ν) (Set.toFinite _) (Function.ne_iff.1 v0)
  have := mul_vec_mem_weight_submodule (S'' := {u | H.wt b ⬝ᵥ ν < u ⬝ᵥ ν}) (S' := {u | H.wt b ⬝ᵥ ν ≤ u ⬝ᵥ ν}) (y := v) (root_element_sub_one_mem (S := subgroup_coefficient_ring ν) (i := i) (by simp [subgroup_coefficient_ring, c.two])
    (by simp [subgroup_coefficient_ring, c.two]) (χ a)) (fun p q => by_contra fun f => q (blm_100 p f))
    (fun p s q f => (lt_add_of_pos_of_le s f).trans_eq (add_dotProduct p q ν).symm) b (lt_irrefl (H.wt b ⬝ᵥ ν))
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_eq_zero] at this
  rw [map_mul, map_matrix_generator _ γ.two, ← mulVec_mulVec, binary_lie_comparison_property.exists_uniform_fixed_space_bounds, RingHom.mapMatrix_apply, diagonal_map (map_zero χ)] at h
  have h' := congrFun h b
  rw [mulVec_diagonal, this] at h'
  exact ⟨_, mul_right_cancel₀ evr_100 h'⟩
omit δ hΛ in
theorem SeparatedWeightHypotheses.partial_derivative_relations : ∃ (r : F) (h : complex_coordinate_condition n F), r ≠ 0 ∧ h i = 0 ∧ (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, a; 0, 1] ∧ (A, x H i a) ∈ CanonicalAnticommutationRelations i j r h) ∧
    (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, 0; a, 1] ∧ A⁻¹.1 = !![1, 0; -a, 1] ∧ (A, x H j (a * r)) ∈ CanonicalAnticommutationRelations i j r h) ∧
    ∀ (u : Fin l → Fˣ) (A : GL (Fin 2) F), A.1.IsDiag → A.1 0 0 = binary_lie_comparison_property.exi_103 u (H.wt i) * A.1 1 1 → (A, binary_lie_comparison_property.exists_uniform_fixed_space_bounds H u) ∈ CanonicalAnticommutationRelations i j r h := by
  obtain ⟨p, hp, up⟩ := γ.weighted_product_bound (γ.homogeneous_triple_comparison c)
  have p0 := up.ne_zero
  have t0 := γ.two.ne_zero
  have q : ∀ s, ad H.L F (Pi.single s 1) *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : F) * p) • (Pi.single s 1 : complex_coordinate_condition n F)) := fun s => by
    rw [ad_mul_vec_eq_neg_swap, binary_lie_comparison_property.bracket_eq_zero_of_fixed_by_pow c γ.two hp, binary_lie_comparison_property.diagonal_mul_vec_single]
  have bracket_quadratic_form_le := q i
  have definable_formula_exists_arrays := q j
  have eva_104 := ad_mul_vec_eq_neg_swap (L := H.L) (R := F) (Pi.single j 1) (Pi.single i 1)
  have definable_exists_finite_coefficient_data : ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ∈ integer_relation_submodule H F {0} := mul_vec_mem_weight_submodule (ad_single_mem_homogeneous_circuit (S := {H.wt i}) rfl) (single_mem_relation_submodule (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; exact c.adj_100)
  rw [c.two] at bracket_quadratic_form_le
  rw [c.deriv_eq_sub_base_value] at definable_formula_exists_arrays
  refine ⟨p⁻¹, (2 * p)⁻¹ • ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1, inv_ne_zero p0, by rw [Pi.smul_apply, definable_exists_finite_coefficient_data i c.specialize_at_vanishing_parameter, smul_zero],
    fun a => ⟨⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, fun M => ?_⟩,
    fun a => ⟨⟨!![1, 0; a, 1], !![1, 0; -a, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, rfl, fun M => ?_⟩, fun u A d e M => ?_⟩
  iterate 2
    simp only [mul_vec_mem_ideal, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_neg, ad_single_mul_vec_self, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104,
      mulVec_zero, Units.inv_mk, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Ring.inverse_eq_inv']
    match_scalars <;> field_simp <;> ring
  have a1 := d (show (0 : Fin 2) ≠ 1 by decide)
  have a2 := d (show (1 : Fin 2) ≠ 0 by decide)
  have a3 := A.det_ne_zero
  have le_one_sub_inv_mul : binary_lie_comparison_property.exi_103 u (H.wt j) = (binary_lie_comparison_property.exi_103 u (H.wt i))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← binary_lie_comparison_property.evaluation_add, c.adj_100, binary_lie_comparison_property.unit_product_zero])
  have iterate_two_pow_le_ack := (binary_lie_comparison_property.exi_103 u (H.wt i)).ne_zero
  rw [det_fin_two, a1, zero_mul, sub_zero] at a3
  have iterate_ack_le_higher_ack := right_ne_zero_of_mul a3
  simp only [mul_vec_mem_ideal, mulVec_add, mulVec_smul, show binary_lie_comparison_property.exists_uniform_fixed_space_bounds H u *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 from funext fun a => by
    by_cases f : H.wt a = 0 <;> simp [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mulVec_diagonal, f, binary_lie_comparison_property.unit_product_zero, definable_exists_finite_coefficient_data a, -mulVec_single, -mulVec_mulVec]]
  simp only [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, binary_lie_comparison_property.diagonal_mul_vec_single, coe_units_inv, inv_def, adjugate_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, a1, a2, e, le_one_sub_inv_mul, Units.val_inv_eq_inv_val, Ring.inverse_eq_inv', smul_eq_mul, mul_zero, sub_zero]
  match_scalars <;> field_simp <;> ring
omit γ δ c hΛ
variable {r : F} {h : complex_coordinate_condition n F} {A : GL (Fin 2) F}
theorem integral_matrix_hypotheses_of_growth (b : (A, g) ∈ CanonicalAnticommutationRelations i j r h) (e : A.1 1 0 = 0) (a) (f : a ≠ i) : g a i = 0 := by
  simpa [mul_vec_mem_ideal, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f] using congrFun (b !![0, 1; 0, 0]) a
theorem off_diagonal_entry_eq_zero (tendsto_inv_pow_at_top_zero : r ≠ 0) (b : (A, g) ∈ CanonicalAnticommutationRelations i j r h) (e : A.1 0 1 = 0) (a) (f : a ≠ j) : g a j = 0 := by
  simpa [mul_vec_mem_ideal, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f, tendsto_inv_pow_at_top_zero, mulVec_smul] using congrFun (b !![0, 0; 1, 0]) a
theorem faithful_killing_representation (weighted_polynomial_degree : i ≠ j) (h0 : h i = 0) (b : (A, g) ∈ CanonicalAnticommutationRelations i j r h) (e : A.1 = !![1, 1; 0, 1]) (f : g i j = 0) : r = 0 := by
  simpa [mul_vec_mem_ideal, e, inv_def, adjugate_fin_two, det_fin_two, mulVec_smul, weighted_polynomial_degree, h0, f] using congrFun (b !![0, 0; 1, 0]) i
theorem conjugate_lower_left_eq_zero {M : transform_compatible 2 F} {s : F} (e : (M - s • (1 : transform_compatible 2 F)).det = 0) (f : M 0 1 ≠ 0) :
    (!![1, 0; -((s - M 0 0) / M 0 1), 1] * M * !![1, 0; (s - M 0 0) / M 0 1, 1]) 1 0 = 0 := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  norm_num at e
  field_simp
  linear_combination -e
variable (F) in
def finite_matrix_condition_10 : Prop := ∀ G : Subgroup (GL (Fin 2) F), (∀ g : GL (Fin 2) F, g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : F, (h.1 - a • (1 : transform_compatible 2 F)).det ≠ 0) → G = ⊤
include γ δ c hΛ
theorem matrix_comparison_of_valuative_condition [Finite F] (admissible_polynomial_family_estimate : finite_matrix_condition_10 F) {S : Submonoid (transform_compatible n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (χ : F →+* k) (hg : g ∈ S) {v : complex_coordinate_condition n k} {z : k}
    (v0 : v ≠ 0) (wed_100 : χ.mapMatrix g *ᵥ v = z • v) (no : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  obtain ⟨r, h, tendsto_inv_pow_at_top_zero, h0, a1, a2, a3⟩ := γ.partial_derivative_relations c
  obtain ⟨η, hη⟩ := γ.exists_uniformization_lattice.exists_primitive_residue_multiple c.specialize_at_vanishing_parameter
  have weighted_polynomial_degree : i ≠ j := fun e => by have := c.deriv_eq_sub_base_value; rw [← e, c.two] at this; omega
  have h_exists_113 : ¬∃ y : Fˣ, χ y = z := fun ⟨y, e⟩ => no ⟨y ^ 2, by simp [e]⟩
  have scaled_det_eq_of_mem_span : ∀ {A B g g'}, (A, g) ∈ CanonicalAnticommutationRelations i j r h → (B, g') ∈ CanonicalAnticommutationRelations i j r h → (A * B, g * g') ∈ CanonicalAnticommutationRelations i j r h := fun a b => mul_mem a b
  obtain ⟨A, hA⟩ := binary_lie_comparison_property.group_generator_induction (P := fun g => ∃ A, (A, g) ∈ CanonicalAnticommutationRelations i j r h)
    (fun u _ => ((isUnit_iff_isUnit_det (diagonal ![(binary_lie_comparison_property.exi_103 u (H.wt i)).1, 1])).2 (by simp)).imp fun A e =>
      a3 u A (by rw [e]; exact isDiag_diagonal _) (by simp [e]))
    (fun b p q s _ => ((hΛ b p).1 q).elim (fun e => by rw [e]; exact (a1 s).imp fun _ f => f.2) fun e => by
      rw [e, ← div_mul_cancel₀ s tendsto_inv_pow_at_top_zero]; exact (a2 (s / r)).imp fun _ f => f.2.2)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, scaled_det_eq_of_mem_span p q⟩) (h1 hg)
  obtain ⟨S', hS⟩ : ∃ S' : Subgroup (GL (Fin 2) F), ∀ B, B ∈ S' ↔ ∃ y ∈ S, (B, y) ∈ CanonicalAnticommutationRelations i j r h :=
    ⟨⟨⟨⟨{B | ∃ y ∈ S, (B, y) ∈ CanonicalAnticommutationRelations i j r h}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, scaled_det_eq_of_mem_span b d⟩⟩, 1, one_mem _, one_mem _⟩,
      fun {B} b => inverse_mem_finite_submonoid b (mul_inv_cancel B) (inv_mul_cancel B)⟩, fun _ => .rfl⟩
  have g1 : ∀ B : GL (Fin 2) F, B.1.IsDiag → B ∈ S' := fun B d => by
    have le_one_sub_inv_mul := B.det_ne_zero
    rw [det_fin_two, d (show (0 : Fin 2) ≠ 1 by decide), zero_mul, sub_zero] at le_one_sub_inv_mul
    exact (hS B).2 ⟨_, h2 (binary_lie_comparison_property.unit_parameter_mem_torus _), a3 (fun s => Units.mk0 _ (div_ne_zero (left_ne_zero_of_mul le_one_sub_inv_mul) (right_ne_zero_of_mul le_one_sub_inv_mul)) ^ η s) B d
      (by rw [binary_lie_comparison_property.prod_powers_eq_pow_dot_product, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ (right_ne_zero_of_mul le_one_sub_inv_mul)])⟩
  have g2 : A.1.trace ≠ 0 := fun e => no (γ.ev δ c hΛ χ (h1 (mul_mem hg hg)) (integral_matrix_hypotheses_of_growth (scaled_det_eq_of_mem_span hA hA) (by
      rw [trace_fin_two] at e
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination A.1 1 0 * e)) v0 (by rw [map_mul, ← mulVec_mulVec, wed_100, mulVec_smul, wed_100, smul_smul, pow_two]))
  have lift_compatibility_of_intertwining : ∀ s : F, (A.1 - s • (1 : transform_compatible 2 F)).det ≠ 0 := fun s e => h_exists_113 (by
    by_cases f : A.1 0 1 = 0
    · exact γ.ev δ c.symm (fun a b => (hΛ a b).trans or_comm) χ (h1 hg) (off_diagonal_entry_eq_zero tendsto_inv_pow_at_top_zero hA f) v0 wed_100
    have t := conjugate_lower_left_eq_zero e f
    generalize (s - A.1 0 0) / A.1 0 1 = s at t
    obtain ⟨C, c1, -, c2⟩ := a2 s
    obtain ⟨D, d1, -, d2⟩ := a2 (-s)
    have k := (hΛ j c.coroot_bracket_basis).2 (Or.inr rfl)
    have e1 := binary_lie_comparison_property.root_element_mul_neg γ.toPairedRepresentationBounds c.coroot_bracket_basis (s * r)
    rw [← neg_mul] at e1
    exact γ.ev δ c hΛ χ (mul_mem (mul_mem (root_element_mem_1 c.coroot_bracket_basis k trivial) (h1 hg)) (root_element_mem_1 c.coroot_bracket_basis k trivial))
      (integral_matrix_hypotheses_of_growth (scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span d2 hA) c2) (by rwa [Units.val_mul, Units.val_mul, c1, d1])) (v := χ.mapMatrix (x H j (-s * r)) *ᵥ v)
      (fun o => v0 (by rw [← one_mulVec v, ← map_one χ.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, o, mulVec_zero]))
      (by rw [mulVec_mulVec, ← map_mul, mul_assoc, e1, mul_one, map_mul, ← mulVec_mulVec, wed_100, mulVec_smul]))
  obtain ⟨B, evr_100, -⟩ := a1 1
  obtain ⟨y, y2, mixed_anticommutator_eq_scaled_delta⟩ := (hS B).1 ((admissible_polynomial_family_estimate S' g1 ⟨A, (hS A).2 ⟨g, hg, hA⟩, g2, lift_compatibility_of_intertwining⟩).ge (Subgroup.mem_top B))
  obtain ⟨t, t1, b, rfl⟩ := γ.exists_extension_matrix_data δ c hΛ (h1 y2) (integral_matrix_hypotheses_of_growth mixed_anticommutator_eq_scaled_delta (by simp [evr_100]))
  obtain ⟨t', t2, -, matrix_submodule_bound_combined⟩ := exists_right_inverse_mem_1 t1
  have blm_100 := mul_mem (h2 t2) y2
  have exi_122 : b ≠ 0 := fun e => by
    obtain ⟨d, rfl⟩ := exists_diagonal_of_mem t1
    exact tendsto_inv_pow_at_top_zero (faithful_killing_representation weighted_polynomial_degree h0 mixed_anticommutator_eq_scaled_delta evr_100 (by rw [e, root_element_zero, mul_one, diagonal_apply_ne _ weighted_polynomial_degree]))
  rw [← mul_assoc, matrix_submodule_bound_combined, one_mul] at blm_100
  by_cases a0 : a = 0
  · rw [a0, root_element_zero]; exact one_mem _
  have := mul_mem (mul_mem (h2 (binary_lie_comparison_property.unit_parameter_mem_top η (Units.mk0 _ (div_ne_zero a0 exi_122)))) blm_100) (h2 (binary_lie_comparison_property.unit_parameter_mem_top (-η) (Units.mk0 _ (div_ne_zero a0 exi_122))))
  rwa [torus_root_commutation, mul_assoc, binary_lie_comparison_property.rpow_two_div_eq, mul_one, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ exi_122] at this

end finite_scale_index.growth_subalgebra
