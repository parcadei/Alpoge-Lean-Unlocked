import P.IntegralFieldRealization_M12698
import P.FgAdjoinAndIsTranscendenceBasis_M04123
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R] {n : Type} {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g}
theorem transpose_inclusion_mul (f : Fin g₀ → Fin g) (A : Matrix (power_series_order_ideal g) n R) : (exi_102 R f)ᵀ * A = A.submatrix (Sum.map f f) id := by
  ext a b; simp [exi_102, mul_apply, one_apply]
theorem mul_selection_matrix (f : Fin g₀ → Fin g) (A : Matrix n (power_series_order_ideal g) R) : A * exi_102 R f = A.submatrix id (Sum.map f f) := by
  ext a b; simp [exi_102, mul_apply, one_apply]
theorem transpose_mul_eq_one_of_injective (hf : Function.Injective f) : (exi_102 R f)ᵀ * exi_102 R f = 1 := by
  rw [transpose_inclusion_mul]; exact submatrix_one _ (hf.sumMap hf)
theorem relation_matrix_mul (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) : exi_102 R f * exi_102 R h = exi_102 R (f ∘ h) := by
  rw [mul_selection_matrix]; ext a (b | b) <;> rfl
theorem relation_matrix_id : exi_102 R (id : Fin g → Fin g) = 1 := by ext a (b | b) <;> rfl
theorem transpose_mul_eq_zero (d : ∀ a b, f a ≠ h b) : (exi_102 R f)ᵀ * exi_102 R h = 0 := by
  rw [transpose_inclusion_mul]; ext (a | a) (b | b) <;> simp [exi_102, one_apply, d]
theorem commute_symplectic_form (f : Fin g₀ → Fin g) : J (Fin g) R * exi_102 R f = exi_102 R f * J (Fin g₀) R := by
  have : exi_102 R f = fromBlocks ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) 0 0 ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) := by
    ext (a | a) (b | b) <;> simp [exi_102, one_apply]
  simp [this, J, fromBlocks_multiply]
theorem transpose_reindex_mul_symplectic (f : Fin g₀ → Fin g) : (exi_102 R f)ᵀ * J (Fin g) R = J (Fin g₀) R * (exi_102 R f)ᵀ := by
  have := congrArg transpose (commute_symplectic_form (R := R) f)
  simpa [J_transpose] using this
theorem diagonal_mul_reindex (d : power_series_order_ideal g → R) (f : Fin g₀ → Fin g) : diagonal d * exi_102 R f = exi_102 R f * diagonal (d ∘ Sum.map f f) := by
  ext a b
  by_cases e : a = Sum.map f f b <;> simp [exi_102, one_apply, e]
theorem map_relation_matrix_1 {S : Type} [CommRing S] (φ : R →+* S) (f : Fin g₀ → Fin g) : (exi_102 R f).map φ = exi_102 S f := by
  ext a b; simp [exi_102, one_apply, apply_ite φ]
theorem entry_bound_of_reindex_mul (hf : Function.Injective f) {N : ℕ} {B : Matrix (power_series_order_ideal g₀) n ℤ} (hB : ∀ i j, |B i j| ≤ N) (x j) :
    |(exi_102 ℤ f * B) x j| ≤ N := by
  by_cases e : ∃ a, x = Sum.map f f a
  · obtain ⟨a, rfl⟩ := e
    have : (exi_102 ℤ f * B).submatrix (Sum.map f f) id = B := by rw [← transpose_inclusion_mul, ← Matrix.mul_assoc, transpose_mul_eq_one_of_injective hf, Matrix.one_mul]
    exact (congrArg abs (congrFun (congrFun this a) j)).le.trans (hB a j)
  · push Not at e
    simp [exi_102, mul_apply, one_apply, e]
theorem padic_conjugate_estimate (hf : Function.Injective f) {N : ℕ} {B : upper_half_plane_relation g₀ ℤ} (hB : ∀ i j, |B i j| ≤ N) (x y) : |up f B x y| ≤ N := by
  have := entry_bound_of_reindex_mul hf (B := (exi_102 ℤ f * B)ᵀ) (fun i j => entry_bound_of_reindex_mul hf hB j i) y x
  have e : exi_102 ℤ f * (exi_102 ℤ f * B)ᵀ = (up f B)ᵀ := by simp [up, Matrix.mul_assoc]
  rwa [e] at this
def reindex_period_matrix (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : upper_half_plane_relation g₀ R →ₗ[R] upper_half_plane_relation g R where
  toFun := up f
  map_add' A B := by simp only [up, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp only [up, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
theorem frobenius_scaling_estimate (A B : upper_half_plane_relation g₀ R) : up f (A + B) = up f A + up f B := (reindex_period_matrix R f).map_add A B
theorem up_sub (A B : upper_half_plane_relation g₀ R) : up f (A - B) = up f A - up f B := (reindex_period_matrix R f).map_sub A B
theorem up_smul (c : R) (A : upper_half_plane_relation g₀ R) : up f (c • A) = c • up f A := (reindex_period_matrix R f).map_smul c A
theorem up_zero : up f (0 : upper_half_plane_relation g₀ R) = 0 := (reindex_period_matrix R f).map_zero
theorem up_mul_1 (hf : Function.Injective f) (A B : upper_half_plane_relation g₀ R) : up f A * up f B = up f (A * B) := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (exi_102 R f)ᵀ, transpose_mul_eq_one_of_injective hf, Matrix.one_mul]
theorem disjoint_lifts_mul_zero (d : ∀ a b, f a ≠ h b) (A : upper_half_plane_relation g₀ R) (B : upper_half_plane_relation g₁ R) : up f A * up h B = 0 := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (exi_102 R f)ᵀ, transpose_mul_eq_zero d, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
theorem transpose_up (A : upper_half_plane_relation g₀ R) : (up f A)ᵀ = up f Aᵀ := by simp [up, Matrix.mul_assoc]
theorem local_section_transport (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) (A : upper_half_plane_relation g₁ R) : up f (up h A) = up (f ∘ h) A := by
  simp only [up, ← relation_matrix_mul, transpose_mul, Matrix.mul_assoc]
theorem upi_100 (A : upper_half_plane_relation g R) : up id A = A := by simp [up, relation_matrix_id]
theorem mul_up_of_intertwines {X : upper_half_plane_relation g R} {Y : upper_half_plane_relation g₀ R} (e : X * exi_102 R f = exi_102 R f * Y) (A : upper_half_plane_relation g₀ R) : X * up f A = up f (Y * A) := by
  simp only [up, ← Matrix.mul_assoc, e]
theorem up_mul_eq_up_mul {X : upper_half_plane_relation g R} {Y : upper_half_plane_relation g₀ R} (e : (exi_102 R f)ᵀ * X = Y * (exi_102 R f)ᵀ) (A : upper_half_plane_relation g₀ R) :
    up f A * X = up f (A * Y) := by simp only [up, Matrix.mul_assoc, e]
theorem map_matrix_up {S : Type} [CommRing S] (φ : R →+* S) (A : upper_half_plane_relation g₀ R) : (up f A).map φ = up f (A.map φ) := by
  rw [up, Matrix.map_mul, Matrix.map_mul, transpose_map, map_relation_matrix_1]; rfl
theorem matrix_denominator_of_inverse (hf : Function.Injective f) (A : upper_half_plane_relation g₀ R) : (exi_102 R f)ᵀ * up f A * exi_102 R f = A := by
  simp only [up, Matrix.mul_assoc, transpose_mul_eq_one_of_injective hf, Matrix.mul_one]
  rw [← Matrix.mul_assoc, transpose_mul_eq_one_of_injective hf, Matrix.one_mul]
theorem eq_of_lift_congruent (hf : Function.Injective f) {A B : upper_half_plane_relation g₀ R} (e : up f A = up f B) : A = B := by
  rw [← matrix_denominator_of_inverse hf A, e, matrix_denominator_of_inverse hf]
theorem germ_expression_bound_mono {A : upper_half_plane_relation g₀ R} (h : PlaceSpecialization A) : PlaceSpecialization (up f A) := by
  rw [PlaceSpecialization, transpose_up, up_mul_eq_up_mul (transpose_reindex_mul_symplectic f), mul_up_of_intertwines (commute_symplectic_form f), ← frobenius_scaling_estimate, h, up_zero]
theorem matrix_reindex_sum_comm (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (X : Matrix (power_series_order_ideal g₀ ⊕ power_series_order_ideal g₁) (power_series_order_ideal g₀ ⊕ power_series_order_ideal g₁) R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) X =
      fromCols (exi_102 R (e ∘ .inl)) (exi_102 R (e ∘ .inr)) * X * (fromCols (exi_102 R (e ∘ .inl)) (exi_102 R (e ∘ .inr)))ᵀ := by
  have : fromCols (exi_102 R (e ∘ .inl)) (exi_102 R (e ∘ .inr)) =
      (1 : upper_half_plane_relation g R).submatrix id ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) := by
    ext a ((b | b) | (b | b)) <;> rfl
  rw [this]
  generalize (Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e) = E
  ext x y
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  simp [-Fintype.sum_sum_type, mul_apply, one_apply]
theorem up_reindex_block_diagonal (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (A : upper_half_plane_relation g₀ R) (B : upper_half_plane_relation g₁ R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e))
      (fromBlocks A 0 0 B) = up (e ∘ .inl) A + up (e ∘ .inr) B := by
  simp [matrix_reindex_sum_comm, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows, up, -reindex_apply]
theorem sum_embedded_identities (a b : ℕ) : up (Fin.castAdd b) (1 : upper_half_plane_relation a R) + up (Fin.natAdd a) (1 : upper_half_plane_relation b R) = 1 :=
  (up_reindex_block_diagonal finSumFinEquiv 1 1).symm.trans (by rw [fromBlocks_one]; exact submatrix_one_equiv _)
theorem block_matrix_entry (A B : upper_half_plane_relation (g + r) R) : sum_root_multiplicity_eq_degree A B = up (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible false) A + up (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible true) B := up_reindex_block_diagonal _ A B
theorem extend_index_comp_cast_add (f : Fin g₀ → Fin g) : ih r f ∘ Fin.castAdd r = Fin.castAdd r ∘ f := funext fun i => by simp [ih]
theorem index_extension_comp_nat_add (f : Fin g₀ → Fin g) : ih r f ∘ Fin.natAdd g₀ = Fin.natAdd g := funext fun i => by simp [ih]
theorem index_lift_id : ih r (id : Fin g → Fin g) = id := funext fun i => by induction i using Fin.addCases <;> simp [ih]
theorem inj_of_index_embedding (hf : Function.Injective f) : Function.Injective (ih r f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [ih, Fin.ext_iff] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact e
theorem injective_sigma_reindex (b : Bool) : Function.Injective (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible (g := g) (r := r) b) := fun x y e => by
  cases b <;> simpa [galois_equivariant_correspondence_growth.reindex_sigma_of_admissible] using e
theorem reindex_false_ne_true (x y : Fin (g + r)) : galois_equivariant_correspondence_growth.reindex_sigma_of_admissible false x ≠ galois_equivariant_correspondence_growth.reindex_sigma_of_admissible true y := by simp [galois_equivariant_correspondence_growth.reindex_sigma_of_admissible]

def ConvexEquivariantParametrization {r₁ : ℕ} (h : Fin (g₁ + r₁) → Fin (g + r)) : Prop :=
  Function.Injective h ∧ ∀ (R : Type) [CommRing R] x, exists_continuous_polynomial_divided_difference g r R (h x) = exists_continuous_polynomial_divided_difference g₁ r₁ R x
theorem convex_parametrization_of_injective (hf : Function.Injective f) : ConvexEquivariantParametrization (ih r f) :=
  ⟨inj_of_index_embedding hf, fun R _ x => by induction x using Fin.addCases <;> simp [ih, exists_continuous_polynomial_divided_difference]⟩
theorem convex_parametrization_bool (b : Bool) : ConvexEquivariantParametrization (g := g + g) (r := r + r) (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible (g := g) (r := r) b) :=
  ⟨injective_sigma_reindex b, fun R _ x => by cases b <;> induction x using Fin.addCases <;> simp [galois_equivariant_correspondence_growth.reindex_sigma_of_admissible, cone_add_add_swap, exists_continuous_polynomial_divided_difference]⟩
section
variable {r₁ : ℕ} {h : Fin (g₁ + r₁) → Fin (g + r)} (H : ConvexEquivariantParametrization h) (A : upper_half_plane_relation (g₁ + r₁) R)
include H
theorem extension_matrix_intertwines_inclusion : eventually_bounded_family_relation_of_mem_adjoin g r R * exi_102 R h = exi_102 R h * eventually_bounded_family_relation_of_mem_adjoin g₁ r₁ R := by
  rw [eventually_bounded_family_relation_of_mem_adjoin, diagonal_mul_reindex, eventually_bounded_family_relation_of_mem_adjoin]; congr 2; ext (a | a) <;> simp [H.2]
theorem projection_intertwines_inclusion : pp g r R * exi_102 R h = exi_102 R h * pp g₁ r₁ R := by
  rw [pp, diagonal_mul_reindex, pp]; congr 2; ext (a | a) <;> simp [H.2]
theorem mul_up_eq_up_mul : eventually_bounded_family_relation_of_mem_adjoin g r R * up h A = up h (eventually_bounded_family_relation_of_mem_adjoin g₁ r₁ R * A) := mul_up_of_intertwines (extension_matrix_intertwines_inclusion H) A
theorem pp_mul_up : pp g r R * up h A = up h (pp g₁ r₁ R * A) := mul_up_of_intertwines (projection_intertwines_inclusion H) A
theorem integral_conjugation_bound : up h A * eventually_bounded_family_relation_of_mem_adjoin g r R = up h (A * eventually_bounded_family_relation_of_mem_adjoin g₁ r₁ R) := up_mul_eq_up_mul (by
  simpa [galois_equivariant_correspondence_growth.G.transpose_adjoined_matrix] using congrArg transpose (extension_matrix_intertwines_inclusion (R := R) H)) A
theorem up_mul_projection : up h A * pp g r R = up h (A * pp g₁ r₁ R) := up_mul_eq_up_mul (by
  simpa [galois_equivariant_correspondence_growth.G.transpose_pp] using congrArg transpose (projection_intertwines_inclusion (R := R) H)) A
end
theorem complementary_blocks_add : eventually_bounded_family_relation_of_mem_adjoin g r R + pp g r R = up (Fin.natAdd g) 1 := by
  rw [eventually_bounded_family_relation_of_mem_adjoin, pp, diagonal_add, ← Matrix.mul_one (diagonal _), ← sum_embedded_identities g r, mul_add, mul_up_of_intertwines (diagonal_mul_reindex _ _),
    mul_up_of_intertwines (diagonal_mul_reindex _ _), mul_one, mul_one]
  convert zero_add _
  · rw [← up_zero (f := Fin.castAdd r), ← diagonal_zero]; congr 2; ext (a | a) <;> simp [exists_continuous_polynomial_divided_difference]
  · rw [← diagonal_one]; congr 1; ext (a | a) <;> simp [exists_continuous_polynomial_divided_difference]
theorem coordinate_product_eq_inf (f : Fin g₀ → Fin g) : up (ih r f) (1 : upper_half_plane_relation (g₀ + r) R) = up (Fin.castAdd r ∘ f) 1 + (eventually_bounded_family_relation_of_mem_adjoin g r R + pp g r R) := by
  rw [← sum_embedded_identities g₀ r, frobenius_scaling_estimate, local_section_transport, local_section_transport, extend_index_comp_cast_add, index_extension_comp_nat_add, complementary_blocks_add]
theorem map_coordinate_matrix_up (hf : Function.Injective f) : up (ih r f) (eventually_bounded_family_relation_of_mem_adjoin g₀ r R) = eventually_bounded_family_relation_of_mem_adjoin g r R := by
  have a : up (ih r f) (eventually_bounded_family_relation_of_mem_adjoin g₀ r R + pp g₀ r R) = eventually_bounded_family_relation_of_mem_adjoin g r R + pp g r R := by rw [complementary_blocks_add, complementary_blocks_add, local_section_transport, index_extension_comp_nat_add]
  have := congrArg (· * eventually_bounded_family_relation_of_mem_adjoin g r R) a
  simpa only [integral_conjugation_bound (convex_parametrization_of_injective hf), add_mul, galois_equivariant_correspondence_growth.G.constant_extension_identity, galois_equivariant_correspondence_growth.G.projection_mul_extension_eq_zero, add_zero] using this
theorem arithmetic_parametrization_up (hf : Function.Injective f) {c : R} {A : upper_half_plane_relation (g₀ + r) R} (h : ArithmeticAnalyticParametrization c A) : ArithmeticAnalyticParametrization c (up (ih r f) A) :=
  ⟨germ_expression_bound_mono h.1, by rw [integral_conjugation_bound (convex_parametrization_of_injective hf), h.2, up_smul, map_coordinate_matrix_up hf]⟩
end

section
variable {R : Type} [Field R] (c c' : R) (a a' : upper_half_plane_relation g R) (v v' : is_admissible_matrix.is_projective_tensor_power g r R) (S S' : IteratedIdealBounds r R)
theorem embed_block_matrix (f : Fin g₀ → Fin g) (c : R) (a : upper_half_plane_relation g₀ R) (v : is_admissible_matrix.is_projective_tensor_power g₀ r R) (S : IteratedIdealBounds r R) :
    up (ih r f) (bounded_aeval_of_common_denominator c a v S) = bounded_aeval_of_common_denominator c (up f a) (exi_102 R f * v) S := by
  have w : ∀ (G : ℕ) (X : Matrix (power_series_order_ideal G ⊕ power_series_order_ideal r) (power_series_order_ideal G ⊕ power_series_order_ideal r) R), reindex (spe_100 G r) (spe_100 G r) X =
      fromCols (exi_102 R (Fin.castAdd r)) (exi_102 R (Fin.natAdd G)) * X *
        (fromCols (exi_102 R (Fin.castAdd r)) (exi_102 R (Fin.natAdd G)))ᵀ := fun G X => matrix_reindex_sum_comm finSumFinEquiv X
  have e : exi_102 R (ih r f) * fromCols (exi_102 R (Fin.castAdd r)) (exi_102 R (Fin.natAdd g₀)) =
      fromCols (exi_102 R (Fin.castAdd r)) (exi_102 R (Fin.natAdd g)) * fromBlocks (exi_102 R f) 0 0 (1 : upper_half_plane_relation r R) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, relation_matrix_mul, relation_matrix_mul, relation_matrix_mul, extend_index_comp_cast_add, index_extension_comp_nat_add]
    simp
  rw [bounded_aeval_of_common_denominator, bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, eval_sum_elim_eq_algebra_map_mul, w, w, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (exi_102 R _)ᵀ,
    ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp [fromBlocks_transpose, fromBlocks_multiply, mul_fromCols, fromRows_mul, Matrix.mul_assoc, transpose_reindex_mul_symplectic, up]
theorem specialize_block_matrix (v' : Matrix (Fin r) (power_series_order_ideal g) R) (c d : IteratedIdealBounds r R) (x y) :
    eval_sum_elim_eq_algebra_map_mul a v v' S c d (spe_100 g r x) (spe_100 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem map_block_construction_1 {K : Type} [Field K] (l : R →+ K) : (bounded_aeval_of_common_denominator c a v S).map l = bounded_aeval_of_common_denominator (l c) (a.map l) (v.map l) (S.map l) := by
  ext x y
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective x
  obtain ⟨y, rfl⟩ := (spe_100 g r).surjective y
  simp only [bounded_aeval_of_common_denominator, map_apply, specialize_block_matrix]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite l, J, mul_apply]
theorem relation_sum_vanishes_iff : bounded_aeval_of_common_denominator (1 : R) 0 (0 : is_admissible_matrix.is_projective_tensor_power g r R) 0 = pp g r R - eventually_bounded_family_relation_of_mem_adjoin g r R := by
  ext x y
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective x
  obtain ⟨y, rfl⟩ := (spe_100 g r).surjective y
  simp only [bounded_aeval_of_common_denominator, specialize_block_matrix, pp, eventually_bounded_family_relation_of_mem_adjoin, Matrix.sub_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, spe_100, exists_continuous_polynomial_divided_difference, neg_ite]
def tensor_power_pairing (R : Type) [Field R] : is_admissible_matrix.is_projective_tensor_power g r R →ₗ[R] is_admissible_matrix.is_projective_tensor_power g r R →ₗ[R] IteratedIdealBounds r R := LinearMap.mk₂ R bilinear_operation_bound
  (fun a b c => by simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bilinear_operation_bound, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bilinear_operation_bound, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem block_sum_eq_reindex_1 : bilinear_operation_bound v v' = tensor_power_pairing R v v' := rfl
theorem bilinear_operation_skew : tensor_power_pairing R v v' = -tensor_power_pairing R v' v := (neg_sub _ _).symm
theorem bilinear_self_eq_zero : tensor_power_pairing R v v = 0 := sub_self _
variable (m1 : block_coordinate_linearity_and_recovery)
include m1
theorem parameters_eq_of_evaluation_eq : bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem block_matrix_add : bounded_aeval_of_common_denominator c a v S + bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem has_complexity_bound_subring : bounded_aeval_of_common_denominator c a v S - bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem denominator_at_zero : bounded_aeval_of_common_denominator (0 : R) 0 (0 : is_admissible_matrix.is_projective_tensor_power g r R) 0 = 0 := by
  simpa only [sub_self] using (has_complexity_bound_subring (0 : R) 0 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r R) 0 0 0 m1).symm
theorem smul_bounded_aeval : c' • bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, denominator_at_zero m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem analytic_parametrization_block (h : PlaceSpecialization a) (h' : S.IsSymm) : ArithmeticAnalyticParametrization (-c) (bounded_aeval_of_common_denominator c a v S) :=
  (((m1 g r).2.1 R _ c).2 ⟨a, v, S, h, h', rfl⟩).imp_right galois_equivariant_correspondence_growth.G.transform_eq_iff_restriction_eq.1
end
end is_admissible_matrix.PointedDifferentialAlgebra
