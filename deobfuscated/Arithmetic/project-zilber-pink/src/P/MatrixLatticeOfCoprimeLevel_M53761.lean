import P.ConvexEquivariantParametrization_M57706
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {f : Fin g₀ → Fin g}
theorem mem_complexification_iff {𝔩 : Lie g} {Y : upper_half_plane_relation g ℂ} : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := mem_complex_span_iff_forall_linear_map (U := 𝔩.toSubmodule)
theorem mem_complexification_mono {𝔩 𝔨 : Lie g} (h : 𝔩 ≤ 𝔨) {Y : upper_half_plane_relation g ℂ} (y : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔨 := mem_complexification_iff.2 fun l => h (mem_complexification_iff.1 y l)
theorem base_change_mem_complex_lie {𝔩 : Lie g} {A : upper_half_plane_relation g ℚ} (h : A ∈ 𝔩) : is_admissible_matrix.toC A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem image_complex_span_mem {W : Type} [AddCommGroup W] [Module ℂ W] {𝔩 : Lie g} (φ : upper_half_plane_relation g ℂ →ₗ[ℂ] W) (V : Submodule ℂ W)
    (h : ∀ A ∈ 𝔩, φ (is_admissible_matrix.toC A) ∈ V) {Y : upper_half_plane_relation g ℂ} (y : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) : φ Y ∈ V := map_scalar_extension_mem (U := 𝔩.toSubmodule) φ V h Y y
theorem span_scalar_tower {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B] (φ : A →ₗ[ℚ] B) {s : Set A}
    {V : Submodule ℚ B} (h : ∀ x ∈ s, φ x ∈ V) {a : A} (ha : a ∈ Submodule.span ℚ s) : φ a ∈ V :=
  (Submodule.span_le (p := V.comap φ)).2 h ha
theorem complexify_up (A : upper_half_plane_relation g₀ ℚ) : is_admissible_matrix.toC (up f A) = up f (is_admissible_matrix.toC A) := map_matrix_up (Rat.castHom ℂ) A
theorem map_up_matrix (l : ℂ →ₗ[ℚ] ℚ) (Y : upper_half_plane_relation g₀ ℂ) : (up f Y).map l = up f (Y.map l) := by
  rw [up, ← map_relation_matrix_1 (Rat.castHom ℂ), ← transpose_map]
  exact (galois_equivariant_correspondence_growth.G.map_mul_base_change l _ _).trans (congrArg (· * _) (galois_equivariant_correspondence_growth.G.map_base_change_mul l _ _))
theorem mem_lie_pushforward_iff (hf : Function.Injective f) {𝔩 : Lie g₀} {A : upper_half_plane_relation g ℚ} : A ∈ lie_pushforward f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀ :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := lie_of_predicate (fun A => ∃ A₀ ∈ 𝔩, A = up f A₀) ⟨0, zero_mem _, up_zero.symm⟩
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, (frobenius_scaling_estimate a b).symm⟩)
    (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔩.smul_mem c x, (up_smul c a).symm⟩)
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, ad_mem_of_mem_derivation_residue x y, by rw [up_mul_1 hf, up_mul_1 hf, up_sub]⟩))).2
    (by rintro _ ⟨a, x, rfl⟩; exact ⟨a, x, rfl⟩) h, fun ⟨a, x, e⟩ => LieSubalgebra.subset_lieSpan ⟨a, x, e.symm⟩⟩
theorem mem_pushforward_iff_exists_lift (hf : Function.Injective f) {𝔩 : Lie g₀} {Y : upper_half_plane_relation g ℂ} :
    Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (lie_pushforward f 𝔩) ↔ ∃ Y₀ ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩, Y = up f Y₀ := by
  refine ⟨fun h => ?_, fun ⟨a, x, e⟩ => mem_complexification_iff.2 fun l => (mem_lie_pushforward_iff hf).2 ⟨_, mem_complexification_iff.1 x l, by rw [e, map_up_matrix]⟩⟩
  obtain ⟨a, x, e⟩ := image_complex_span_mem .id ((is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩).map (reindex_period_matrix ℂ f)) (fun A hA => by
    obtain ⟨a, x, rfl⟩ := (mem_lie_pushforward_iff hf).1 hA
    exact ⟨_, base_change_mem_complex_lie x, (complexify_up a).symm⟩) h
  exact ⟨a, x, e.symm⟩
theorem subobject_ultraproduct_of_matrix_identities : SubobjectUltraproduct := fun g₀ g r f hf => ⟨inj_of_index_embedding hf, fun R _ => ⟨transpose_mul_eq_one_of_injective hf, commute_symplectic_form f, fun j => by
    ext a; simp [low, exi_102, ih, one_apply, Pi.single_apply]⟩, fun R _ => embed_block_matrix f,
  fun _ => ⟨fun _ => mem_lie_pushforward_iff hf, fun _ => mem_pushforward_iff_exists_lift hf⟩⟩

variable {𝔞 𝔫 : Lie g} (h : ∀ a ∈ 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫)
include h
theorem mem_adjoin_inv_iff_mul_pow_mem {A : upper_half_plane_relation g ℚ} : A ∈ 𝔞 ⊔ 𝔫 ↔ ∃ a ∈ 𝔞, A - a ∈ 𝔫 :=
  ⟨fun x => (sup_le (c := lie_of_predicate (fun A => ∃ a ∈ 𝔞, A - a ∈ 𝔫) ⟨0, zero_mem _, by simp⟩
    (fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, add_mem x z, by convert add_mem y w using 1; abel⟩)
    (fun c _ ⟨a, x, y⟩ => ⟨_, 𝔞.smul_mem c x, by rw [← smul_sub]; exact 𝔫.smul_mem c y⟩)
    fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, ad_mem_of_mem_derivation_residue x z, by
      convert add_mem (sub_mem (h a x _ w) (h b z _ y)) (ad_mem_of_mem_derivation_residue y w) using 1; noncomm_ring⟩)
    (fun a x => ⟨a, x, by simp⟩) fun n y => ⟨0, zero_mem _, by simpa using y⟩) x,
    fun ⟨a, x, y⟩ => by simpa using add_mem (le_sup_left (b := 𝔫) x) (le_sup_right (a := 𝔞) y)⟩
theorem mem_sup_iff_sub_mem {Y : upper_half_plane_relation g ℂ} : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (𝔞 ⊔ 𝔫) ↔ ∃ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞, Y - a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫 := by
  refine ⟨fun x => ?_, fun ⟨a, x, y⟩ => by simpa using add_mem (mem_complexification_mono le_sup_left x) (mem_complexification_mono le_sup_right y)⟩
  obtain ⟨a, x, n, y, e⟩ := Submodule.mem_sup.1 (image_complex_span_mem .id (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞 ⊔ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫) (fun A hA => by
    obtain ⟨a, x, y⟩ := (mem_adjoin_inv_iff_mul_pow_mem h).1 hA
    exact Submodule.mem_sup.2 ⟨_, base_change_mem_complex_lie x, _, base_change_mem_complex_lie y, (galois_equivariant_correspondence_growth.G.matrix_base_change_add _ _).symm.trans (by simp [is_admissible_matrix.toC])⟩) x)
  exact ⟨a, x, by rw [← show a + n = Y from e]; simpa using y⟩
end

section
variable {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f)
def matrix_lattice_of_coprime_level (f : Fin g₀ → Fin g) (A : upper_half_plane_relation g₀ R) : upper_half_plane_relation g R := up f A + (1 - up f 1)
theorem matrix_lift_one_1 : matrix_lattice_of_coprime_level f (1 : upper_half_plane_relation g₀ R) = 1 := by simp [matrix_lattice_of_coprime_level]
theorem map_matrix_lattice {S : Type} [CommRing S] (φ : R →+* S) (A : upper_half_plane_relation g₀ R) : (matrix_lattice_of_coprime_level f A).map φ = matrix_lattice_of_coprime_level f (A.map φ) := by
  change φ.mapMatrix _ = _
  rw [matrix_lattice_of_coprime_level, map_add, map_sub, map_one]
  exact congrArg₂ _ (map_matrix_up φ A) (congrArg _ ((map_matrix_up φ 1).trans (congrArg _ (map_one φ.mapMatrix))))
include hf
theorem lift_mul_up (A B : upper_half_plane_relation g₀ R) : matrix_lattice_of_coprime_level f A * up f B = up f (A * B) := by simp [matrix_lattice_of_coprime_level, add_mul, sub_mul, up_mul_1 hf]
theorem up_mul_lattice (A B : upper_half_plane_relation g₀ R) : up f A * matrix_lattice_of_coprime_level f B = up f (A * B) := by simp [matrix_lattice_of_coprime_level, mul_add, mul_sub, up_mul_1 hf]
theorem matrix_lift_mul_1 (A B : upper_half_plane_relation g₀ R) : matrix_lattice_of_coprime_level f A * matrix_lattice_of_coprime_level f B = matrix_lattice_of_coprime_level f (A * B) := by
  rw [matrix_lattice_of_coprime_level, add_mul, sub_mul, up_mul_lattice hf, up_mul_lattice hf]; simp [matrix_lattice_of_coprime_level]
theorem lattice_map_mem_symplectic_group {A : upper_half_plane_relation g₀ R} (h : A ∈ symplecticGroup (Fin g₀) R) : matrix_lattice_of_coprime_level f A ∈ symplecticGroup (Fin g) R := by
  rw [SymplecticGroup.mem_iff'] at h ⊢
  have e : (matrix_lattice_of_coprime_level f A)ᵀ * J (Fin g) R = up f (Aᵀ * J (Fin g₀) R) + (J (Fin g) R - up f (J (Fin g₀) R)) := by
    simp [matrix_lattice_of_coprime_level, transpose_up, add_mul, sub_mul, up_mul_eq_up_mul (transpose_reindex_mul_symplectic f)]
  rw [e, add_mul, sub_mul, up_mul_lattice hf, up_mul_lattice hf, h, matrix_lattice_of_coprime_level, mul_add, mul_sub, mul_up_of_intertwines (commute_symplectic_form f), mul_up_of_intertwines (commute_symplectic_form f)]
  simp
theorem upp_100 : up (ih r f) (pp g₀ r R) = pp g r R := by
  have a : up (ih r f) (eventually_bounded_family_relation_of_mem_adjoin g₀ r R + pp g₀ r R) = eventually_bounded_family_relation_of_mem_adjoin g r R + pp g r R := by rw [complementary_blocks_add, complementary_blocks_add, local_section_transport, index_extension_comp_nat_add]
  rwa [frobenius_scaling_estimate, map_coordinate_matrix_up hf, add_right_inj] at a
variable {n : upper_half_plane_relation (g + r) R} {A : upper_half_plane_relation (g₀ + r) R} {c : R} (k : ArithmeticAnalyticParametrization 0 n)
include k
theorem lift_mul_eq_smul (o : (exi_102 R (Fin.castAdd r ∘ f))ᵀ * n = 0) (hA : A * eventually_bounded_family_relation_of_mem_adjoin g₀ r R = c • eventually_bounded_family_relation_of_mem_adjoin g₀ r R) :
    up (ih r f) A * n = c • (eventually_bounded_family_relation_of_mem_adjoin g r R * n) := by
  have e : up (ih r f) 1 * n = eventually_bounded_family_relation_of_mem_adjoin g r R * n := by
    rw [coordinate_product_eq_inf, add_mul, add_mul, k.p, up, Matrix.mul_assoc, o]; simp
  rw [← mul_one A, ← up_mul_1 (inj_of_index_embedding hf), mul_assoc, e, ← mul_assoc, integral_conjugation_bound (convex_parametrization_of_injective hf), hA, up_smul, map_coordinate_matrix_up hf, smul_mul_assoc]
theorem mul_lift_eq_smul (o : n * exi_102 R (Fin.castAdd r ∘ f) = 0) (hA : pp g₀ r R * A = c • pp g₀ r R) :
    n * up (ih r f) A = c • (n * pp g r R) := by
  have e : n * up (ih r f) 1 = n * pp g r R := by
    rw [coordinate_product_eq_inf, mul_add, mul_add, k.2, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, o]; simp
  rw [← one_mul A, ← up_mul_1 (inj_of_index_embedding hf), ← mul_assoc, e, mul_assoc, pp_mul_up (convex_parametrization_of_injective hf), hA, up_smul, upp_100 hf, mul_smul_comm]
end

def lie_index_condition (f : Fin g₀ → Fin g) (𝔫 : Lie (g + r)) : Prop := ∀ n ∈ 𝔫, ArithmeticAnalyticParametrization 0 n ∧ eventually_bounded_family_relation_of_mem_adjoin g r ℚ * n + n * pp g r ℚ ∈ 𝔫 ∧
  (exi_102 ℚ (Fin.castAdd r ∘ f))ᵀ * n = 0 ∧ n * exi_102 ℚ (Fin.castAdd r ∘ f) = 0

section
variable {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 h_arg_8307 : Lie (g + r)}
include hf
theorem commutator_mem_of_pushforward (h : lie_index_condition f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, rational_block_condition A) :
    ∀ a ∈ lie_pushforward (ih r f) 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫 := fun a x n y => by
  obtain ⟨A, hA, rfl⟩ := (mem_lie_pushforward_iff (inj_of_index_embedding hf)).1 x
  obtain ⟨c, k⟩ := galois_equivariant_correspondence_growth.G.theta_elimination_iff.1 (ha A hA)
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  rw [lift_mul_eq_smul hf h1 h3 k.2, mul_lift_eq_smul hf h1 h4 (k.p.trans (neg_smul _ _).symm), neg_smul, sub_neg_eq_add, ← smul_add]
  exact 𝔫.smul_mem c h2
theorem finite_index_span_lie_pushforward {𝔩 : Lie g₀} {N : ℕ} (h : finite_index_span_condition 𝔩.toSubmodule N) : finite_index_span_condition (lie_pushforward f 𝔩).toSubmodule N := fun A hA => by
  obtain ⟨a, x, rfl⟩ := (mem_lie_pushforward_iff hf).1 hA
  change reindex_period_matrix ℚ f a ∈ _
  refine span_scalar_tower _ ?_ (h x)
  rintro _ ⟨y, B, b, rfl⟩
  exact Submodule.subset_span ⟨(mem_lie_pushforward_iff hf).2 ⟨_, y, rfl⟩, up f B, padic_conjugate_estimate hf b, map_matrix_up (Int.castRingHom ℚ) B⟩
theorem exists_local_analytic_test (h : lie_index_condition f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, rational_block_condition A) {N : ℕ} (s : PolynomialExpressionBound 𝔞 N) (s' : finite_index_span_condition 𝔫.toSubmodule N) :
    ∃ 𝔮 : Lie (g + r), (∀ A ∈ 𝔮, rational_block_condition A) ∧ PolynomialExpressionBound 𝔮 N ∧ ∀ Y, Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔮 ↔ ∃ A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞, Y - up (ih r f) A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫 := by
  have b := commutator_mem_of_pushforward hf h ha
  have hi := inj_of_index_embedding (r := r) hf
  refine ⟨lie_pushforward (ih r f) 𝔞 ⊔ 𝔫, fun A hA => ?_, ?_, fun Y => (mem_sup_iff_sub_mem b).trans ⟨fun ⟨a, x, y⟩ => ?_,
    fun ⟨a, x, y⟩ => ⟨_, (mem_pushforward_iff_exists_lift hi).2 ⟨a, x, rfl⟩, y⟩⟩⟩
  · obtain ⟨_, x', y⟩ := (mem_adjoin_inv_iff_mul_pow_mem b).1 hA
    obtain ⟨a, x, rfl⟩ := (mem_lie_pushforward_iff hi).1 x'
    obtain ⟨c, k⟩ := galois_equivariant_correspondence_growth.G.theta_elimination_iff.1 (ha a x)
    exact galois_equivariant_correspondence_growth.G.theta_elimination_iff.2 ⟨_, by simpa using (arithmetic_parametrization_up hf k).add (h _ y).1⟩
  · obtain ⟨δ, hδ, s⟩ := s
    have inv : (⟨matrix_lattice_of_coprime_level (ih r f) δ.1, lattice_map_mem_symplectic_group hi δ.2⟩ : GermExpressionBound (g + r))⁻¹ = ⟨matrix_lattice_of_coprime_level (ih r f) δ⁻¹.1, lattice_map_mem_symplectic_group hi δ⁻¹.2⟩ :=
      inv_eq_of_mul_eq_one_right (Subtype.ext ((matrix_lift_mul_1 hi _ _).trans
        ((congrArg _ (congrArg Subtype.val (mul_inv_cancel δ))).trans matrix_lift_one_1)))
    have exists_uniform_fixed_space_bounds : ∀ A : upper_half_plane_relation (g₀ + r) ℤ, exists_derivation_over_algebraic_extension (matrix_lattice_of_coprime_level (ih r f) A) = matrix_lattice_of_coprime_level (ih r f) (exists_derivation_over_algebraic_extension A) := map_matrix_lattice (Int.castRingHom ℚ)
    refine ⟨⟨matrix_lattice_of_coprime_level (ih r f) δ.1, lattice_map_mem_symplectic_group hi δ.2⟩, galois_equivariant_correspondence_growth.G.adjoin_constants_int_eq.2 ?_, fun A hA => ?_⟩
    · rw [← map_coordinate_matrix_up hf]; exact (lift_mul_up hi _ _).trans (congrArg _ (galois_equivariant_correspondence_growth.G.adjoin_constants_int_eq.1 hδ))
    simp only [inv, exists_uniform_fixed_space_bounds]
    obtain ⟨_, x', y⟩ := (mem_adjoin_inv_iff_mul_pow_mem b).1 hA
    obtain ⟨a, x, rfl⟩ := (mem_lie_pushforward_iff hi).1 x'
    rw [← add_sub_cancel (reindex_period_matrix ℚ (ih r f) a) A]
    refine add_mem (span_scalar_tower _ ?_ (s x)) (Submodule.span_mono ?_ (s' y))
    · rintro a ⟨x, B, b, e⟩
      refine Submodule.subset_span ⟨le_sup_left (b := 𝔫) ((mem_lie_pushforward_iff hi).2 ⟨_, x, rfl⟩), up _ B, padic_conjugate_estimate hi b, ?_⟩
      exact (map_matrix_up (Int.castRingHom ℚ) B).trans ((congrArg _ e).trans (by rw [← up_mul_lattice hi, ← lift_mul_up hi]; rfl))
    · rintro n ⟨y, B, b, e⟩
      obtain ⟨h1, -, h3, h4⟩ := h n y
      refine ⟨le_sup_right (a := lie_pushforward (ih r f) 𝔞) y, B, b, e.trans ?_⟩
      have l : matrix_lattice_of_coprime_level (ih r f) (exists_derivation_over_algebraic_extension δ.1) * n = n := by
        rw [matrix_lattice_of_coprime_level, add_mul, sub_mul, lift_mul_eq_smul (A := exists_derivation_over_algebraic_extension δ.1) hf h1 h3 ((galois_equivariant_correspondence_growth.G.mul_adjoined_constants_eq hδ).trans (one_smul _ _).symm),
          lift_mul_eq_smul hf h1 h3 ((one_mul _).trans (one_smul _ _).symm)]
        simp
      rw [l, matrix_lattice_of_coprime_level, mul_add, mul_sub, mul_lift_eq_smul (A := exists_derivation_over_algebraic_extension δ⁻¹.1) hf h1 h4 ((galois_equivariant_correspondence_growth.G.projection_mul_integral_matrix (galois_equivariant_correspondence_growth.G.admissible_inv hδ)).trans (one_smul _ _).symm),
        mul_lift_eq_smul hf h1 h4 ((mul_one _).trans (one_smul _ _).symm)]
      simp
  · obtain ⟨a', x', rfl⟩ := (mem_pushforward_iff_exists_lift hi).1 x
    exact ⟨a', x', y⟩
end

def coordinate_reduction_map (f : Fin g₀ → Fin g) : Fin (g₀ + g₀) → Fin (g + g) :=
  Fin.addCases (fun i => Fin.castAdd g (f i)) fun i => Fin.natAdd g (f i)
theorem coordinate_reduction_injective {f : Fin g₀ → Fin g} (hf : Function.Injective f) : Function.Injective (coordinate_reduction_map f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [coordinate_reduction_map, Fin.ext_iff, -Fin.natAdd_eq_addNat] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact congrArg _ (hf (Fin.ext e))
theorem reindex_admissible_sigma (f : Fin g₀ → Fin g) (b : Bool) :
    ih (r + r) (coordinate_reduction_map f) ∘ galois_equivariant_correspondence_growth.reindex_sigma_of_admissible (g := g₀) (r := r) b = galois_equivariant_correspondence_growth.reindex_sigma_of_admissible b ∘ ih r f := funext fun i => by
  cases b <;> induction i using Fin.addCases <;> simp [ih, coordinate_reduction_map, galois_equivariant_correspondence_growth.reindex_sigma_of_admissible, cone_add_add_swap, -Fin.natAdd_eq_addNat]
theorem root_multiplicity_lift {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A B : upper_half_plane_relation (g₀ + r) R) :
    up (ih (r + r) (coordinate_reduction_map f)) (sum_root_multiplicity_eq_degree A B) = sum_root_multiplicity_eq_degree (up (ih r f) A) (up (ih r f) B) := by
  simp only [block_matrix_entry, frobenius_scaling_estimate, local_section_transport, reindex_admissible_sigma]
theorem pair_eq_of_root_data_eq {R : Type} [CommRing R] {A B A' B' : upper_half_plane_relation (g + r) R} (e : sum_root_multiplicity_eq_degree A B = sum_root_multiplicity_eq_degree A' B') : A = A' ∧ B = B' := by
  have := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨this.1, this.2.2.2⟩
theorem mul_relation_eq_zero_of_tail_zero {G : ℕ} {F : Fin (g₀ + g₁) → Fin G} {X : upper_half_plane_relation G ℚ} (a : X * exi_102 ℚ (F ∘ Fin.castAdd g₁) = 0)
    (b : X * exi_102 ℚ (F ∘ Fin.natAdd g₀) = 0) : X * exi_102 ℚ F = 0 := by
  rw [← relation_matrix_mul, ← Matrix.mul_assoc] at a b
  rw [← Matrix.mul_one (X * _), ← sum_embedded_identities g₀ g₁]
  simp [up, Matrix.mul_add, ← Matrix.mul_assoc, a, b]
theorem lie_index_condition_restrict {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (h : lie_index_condition f 𝔫) (b : Bool) :
    lie_index_condition (r := r + r) (coordinate_reduction_map f) (lie_pushforward (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible b) 𝔫) := fun a x => by
  obtain ⟨n, y, rfl⟩ := (mem_lie_pushforward_iff (injective_sigma_reindex b)).1 x
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  have key : ∀ n : upper_half_plane_relation (g + r) ℚ, n * exi_102 ℚ (Fin.castAdd r ∘ f) = 0 →
      up (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible b) n * exi_102 ℚ (Fin.castAdd (r + r) ∘ coordinate_reduction_map f) = 0 := fun n e => by
    have e1 : (Fin.castAdd (r + r) ∘ coordinate_reduction_map f) ∘ Fin.castAdd g₀ = galois_equivariant_correspondence_growth.reindex_sigma_of_admissible false ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [coordinate_reduction_map, galois_equivariant_correspondence_growth.reindex_sigma_of_admissible, cone_add_add_swap, -Fin.natAdd_eq_addNat]
    have e2 : (Fin.castAdd (r + r) ∘ coordinate_reduction_map f) ∘ Fin.natAdd g₀ = galois_equivariant_correspondence_growth.reindex_sigma_of_admissible true ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [coordinate_reduction_map, galois_equivariant_correspondence_growth.reindex_sigma_of_admissible, cone_add_add_swap, -Fin.natAdd_eq_addNat]
    have z : ∀ b', up (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible b) n * exi_102 ℚ (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible b' ∘ Fin.castAdd r ∘ f) = 0 := fun b' => by
      rw [← relation_matrix_mul, up, Matrix.mul_assoc, ← Matrix.mul_assoc (exi_102 ℚ _)ᵀ]
      cases b <;> cases b' <;>
        simp [transpose_mul_eq_one_of_injective (injective_sigma_reindex _), transpose_mul_eq_zero reindex_false_ne_true, transpose_mul_eq_zero fun x y => (reindex_false_ne_true y x).symm, Matrix.mul_assoc, e]
    exact mul_relation_eq_zero_of_tail_zero (e1 ▸ z false) (e2 ▸ z true)
  refine ⟨⟨germ_expression_bound_mono h1.1, by rw [integral_conjugation_bound (convex_parametrization_bool b), h1.2, zero_smul, zero_smul, up_zero]⟩, (mem_lie_pushforward_iff (injective_sigma_reindex b)).2 ⟨_, h2, by
    rw [mul_up_eq_up_mul (convex_parametrization_bool b), up_mul_projection (convex_parametrization_bool b), frobenius_scaling_estimate]⟩, ?_, key n h4⟩
  simpa [transpose_up] using congrArg transpose (key nᵀ (by simpa using congrArg transpose h3))

theorem polynomial_expression_reindex {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 h_arg_8307 : Lie (g + r)} (h : lie_index_condition f 𝔫) (h' : lie_index_condition f h_arg_8307)
    {𝔞 : Lie ((g₀ + g₀) + (r + r))} (ha : ∀ A ∈ 𝔞, rational_block_condition A) {N : ℕ} (s : PolynomialExpressionBound 𝔞 N) (t : finite_index_span_condition 𝔫.toSubmodule N)
    (t' : finite_index_span_condition h_arg_8307.toSubmodule N) : ∃ 𝔮 : Lie ((g + g) + (r + r)), (∀ A ∈ 𝔮, rational_block_condition A) ∧ PolynomialExpressionBound 𝔮 N ∧
      ∀ Y' Y : upper_half_plane_relation (g + r) ℂ, sum_root_multiplicity_eq_degree Y' Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔮 ↔ ∃ A' A : upper_half_plane_relation (g₀ + r) ℂ, sum_root_multiplicity_eq_degree A' A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞 ∧
        Y' - up (ih r f) A' ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral h_arg_8307 ∧ Y - up (ih r f) A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫 := by
  have b : ∀ a ∈ lie_pushforward (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible false) h_arg_8307, ∀ n ∈ lie_pushforward (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible true) 𝔫, a * n - n * a ∈ lie_pushforward (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible true) 𝔫 := fun a x n y => by
    obtain ⟨a, -, rfl⟩ := (mem_lie_pushforward_iff (injective_sigma_reindex _)).1 x
    obtain ⟨n, -, rfl⟩ := (mem_lie_pushforward_iff (injective_sigma_reindex _)).1 y
    rw [disjoint_lifts_mul_zero reindex_false_ne_true, disjoint_lifts_mul_zero fun x y => (reindex_false_ne_true y x).symm, sub_self]
    exact zero_mem _
  obtain ⟨𝔮, p, z, e⟩ := exists_local_analytic_test (r := r + r) (𝔫 := lie_pushforward (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible false) h_arg_8307 ⊔ lie_pushforward (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible true) 𝔫) (coordinate_reduction_injective hf) (fun n y => by
    obtain ⟨a, x, y⟩ := (mem_adjoin_inv_iff_mul_pow_mem b).1 y
    obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := lie_index_condition_restrict h' false a x
    obtain ⟨evr_100, blm_100, def_100, par_102⟩ := lie_index_condition_restrict h true _ y
    rw [← add_sub_cancel a n]
    exact ⟨by simpa using a1.add evr_100, (mem_adjoin_inv_iff_mul_pow_mem b).2 ⟨_, a2, by convert blm_100 using 1; noncomm_ring⟩,
      by rw [Matrix.mul_add, a3, def_100, add_zero], by rw [Matrix.add_mul, le_one_sub_inv_mul, par_102, add_zero]⟩) ha s (fun n y => by
    obtain ⟨a, x, y⟩ := (mem_adjoin_inv_iff_mul_pow_mem b).1 y
    rw [← add_sub_cancel a n]
    refine add_mem (Submodule.span_mono ?_ (finite_index_span_lie_pushforward (injective_sigma_reindex _) t' x)) (Submodule.span_mono ?_ (finite_index_span_lie_pushforward (injective_sigma_reindex _) t y))
    · exact fun _ w => ⟨le_sup_left (b := lie_pushforward (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible true) 𝔫) w.1, w.2⟩
    · exact fun _ w => ⟨le_sup_right (a := lie_pushforward (galois_equivariant_correspondence_growth.reindex_sigma_of_admissible false) h_arg_8307) w.1, w.2⟩)
  refine ⟨𝔮, p, z, fun Y' Y => (e _).trans ⟨fun ⟨A, x, y⟩ => ?_, fun ⟨A', A, x, y', y⟩ => ⟨_, x, (mem_sup_iff_sub_mem b).2
    ⟨_, (mem_pushforward_iff_exists_lift (injective_sigma_reindex _)).2 ⟨_, y', rfl⟩, (mem_pushforward_iff_exists_lift (injective_sigma_reindex _)).2 ⟨_, y, by
      simp only [root_multiplicity_lift]; simp only [block_matrix_entry, up_sub]; abel⟩⟩⟩⟩⟩
  obtain ⟨a, mixed_anticommutator_eq_scaled_delta, y2⟩ := (mem_sup_iff_sub_mem b).1 y
  obtain ⟨n', y', rfl⟩ := (mem_pushforward_iff_exists_lift (injective_sigma_reindex _)).1 mixed_anticommutator_eq_scaled_delta
  obtain ⟨n, y, w⟩ := (mem_pushforward_iff_exists_lift (injective_sigma_reindex _)).1 y2
  have hi := inj_of_index_embedding (r := r + r) (coordinate_reduction_injective hf)
  have tez_100 : up (ih (r + r) (coordinate_reduction_map f)) A = sum_root_multiplicity_eq_degree (Y' - n') (Y - n) := by
    simp only [block_matrix_entry, up_sub] at w ⊢; rw [← w]; abel
  have o : up (ih (r + r) (coordinate_reduction_map f)) (1 : upper_half_plane_relation _ ℂ) = sum_root_multiplicity_eq_degree (up (ih r f) 1) (up (ih r f) 1) := by
    rw [← root_multiplicity_lift, sum_root_multiplicity_eq_degree, fromBlocks_one]; exact congrArg _ (submatrix_one_equiv _).symm
  have twm_100 : up (ih (r + r) (coordinate_reduction_map f)) A = sum_root_multiplicity_eq_degree (up (ih r f) ((exi_102 ℂ (ih r f))ᵀ * (Y' - n') * exi_102 ℂ (ih r f)))
      (up (ih r f) ((exi_102 ℂ (ih r f))ᵀ * (Y - n) * exi_102 ℂ (ih r f))) := by
    rw [← one_mul A, ← mul_one (1 * A), ← up_mul_1 hi, ← up_mul_1 hi, tez_100, o]
    simp only [block_matrix_entry, add_mul, mul_add, up_mul_1 (injective_sigma_reindex _), disjoint_lifts_mul_zero reindex_false_ne_true, disjoint_lifts_mul_zero fun x y => (reindex_false_ne_true y x).symm,
      add_zero, zero_add]
    simp only [up, Matrix.mul_one, Matrix.mul_assoc]
  obtain ⟨u', u⟩ := pair_eq_of_root_data_eq (tez_100.symm.trans twm_100)
  rw [← root_multiplicity_lift] at twm_100
  exact ⟨_, _, eq_of_lift_congruent hi twm_100 ▸ x, by rw [← u']; simpa using y', by rw [← u]; simpa using y⟩
end is_admissible_matrix.PointedDifferentialAlgebra
