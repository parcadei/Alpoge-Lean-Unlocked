import P.IsIntegralOfPrimeLocalTests_M15827
import P.StableFieldBound_M42522

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.ArithmeticMatrixTheory
open Matrix SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding)

section
variable {m n : ℕ} {L : Type} [Field L] [CharZero L] {S : Fin m → ℂ} {X Z N : ℕ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L}

def BoundedProductRing (E : IntermediateField (matrix_submodule T) L) (ev : divisor_section_space_1 T →+* ℂ) (w : ValuationSubring ℂ) : Subring L where
  carrier := {f | ∃ α ∈ mem_valuation_subring_of_over T, α ∈ E ∧ w.valuation (val ev α) = 1 ∧ α * f ∈ mem_valuation_subring_of_over T}
  mul_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩
    refine ⟨α * β, mul_mem h1 shifted_commutator_sandwich_eq_zero, mul_mem h2 mul_106, ?_, ?_⟩
    · rw [scalar_extension_condition_1.residue_congr_mul _ (scalar_extension_condition_1.mem_field_of_mem_valuation_set h1) (scalar_extension_condition_1.mem_field_of_mem_valuation_set shifted_commutator_sandwich_eq_zero), map_mul, h3, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, one_mul]
    · rw [mul_mul_mul_comm]; exact mul_mem h4 scaled_product_le_scaled_sq
  add_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩
    refine ⟨α * β, mul_mem h1 shifted_commutator_sandwich_eq_zero, mul_mem h2 mul_106, ?_, ?_⟩
    · rw [scalar_extension_condition_1.residue_congr_mul _ (scalar_extension_condition_1.mem_field_of_mem_valuation_set h1) (scalar_extension_condition_1.mem_field_of_mem_valuation_set shifted_commutator_sandwich_eq_zero), map_mul, h3, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, one_mul]
    · have : α * β * (a + b) = β * (α * a) + α * (β * b) := by ring
      rw [this]; exact add_mem (mul_mem shifted_commutator_sandwich_eq_zero h4) (mul_mem h1 scaled_product_le_scaled_sq)
  one_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using one_mem (mem_valuation_subring_of_over T)⟩
  zero_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using zero_mem (mem_valuation_subring_of_over T)⟩
  neg_mem' := by
    rintro a ⟨α, h1, h2, h3, h4⟩
    exact ⟨α, h1, h2, h3, by rw [mul_neg]; exact neg_mem h4⟩
variable {E : IntermediateField (matrix_submodule T) L} {ev : divisor_section_space_1 T →+* ℂ} {w : ValuationSubring ℂ}

lemma mem_bounded_product_of_nat_mul {k : ℕ} (hk : w.valuation (k : ℂ) = 1) {f : L} (h : k * f ∈ mem_valuation_subring_of_over T) : f ∈ BoundedProductRing E ev w :=
  ⟨k, natCast_mem _ k, natCast_mem _ k, by rwa [scalar_extension_condition_1.val_nat_cast], h⟩
lemma mem_bounded_product_ring {f : L} (h : f ∈ mem_valuation_subring_of_over T) : f ∈ BoundedProductRing E ev w := mem_bounded_product_of_nat_mul (k := 1) (by simp) (by simpa using h)
lemma bounded_product_ring_le {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : eval_valuation_subring_compatibility T E ev w O) : BoundedProductRing E ev w ≤ O.toSubring := by
  rintro f ⟨α, h1, h2, h3, h4⟩
  have a1 : O.valuation α = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (scalar_extension_condition_1.mem_valuation_intersection_iff.1 h1 O hT))
    (not_lt.1 fun c => (h α h1 h2 c).ne h3)
  have := (O.valuation_le_one_iff _).2 (scalar_extension_condition_1.mem_valuation_intersection_iff.1 h4 O hT)
  rw [map_mul, a1, one_mul] at this
  exact (O.valuation_le_one_iff _).1 this
lemma valuation_le_of_section_mul (h : ProjectiveImageCriterion S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) {f a b : L} (hf : f ∈ BoundedProductRing E ev w) (ha : a ∈ divisor_section_space_1 T)
    (hb : b ∈ divisor_section_space_1 T) (e : f * b = a) : w.valuation (val ev a) ≤ w.valuation (val ev b) := by
  obtain ⟨α, h1, -, h3, h4⟩ := hf
  have : val ev (α * a) = val ev (α * f * b) := by rw [mul_assoc, e]
  rw [scalar_extension_condition_1.residue_congr_mul _ (scalar_extension_condition_1.mem_field_of_mem_valuation_set h1) ha, scalar_extension_condition_1.residue_congr_mul _ (scalar_extension_condition_1.mem_field_of_mem_valuation_set h4) hb] at this
  have t := congrArg w.valuation this
  rw [map_mul, map_mul, h3, one_mul] at t
  rw [t]; exact mul_le_of_le_one_left' (eval_mem_weight_filtration h w hw h4)
lemma valuation_eval_lt_one {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : eval_valuation_subring_compatibility T E ev w O) {f : L} (hf : f ∈ BoundedProductRing E ev w)
    (hE : f ∈ E) (hq : f ∈ divisor_section_space_1 T) (h0 : O.valuation f < 1) : w.valuation (val ev f) < 1 := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  have := h _ h4 (mul_mem h2 hE) (by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (scalar_extension_condition_1.mem_valuation_intersection_iff.1 h1 O hT))).trans_lt h0)
  rwa [scalar_extension_condition_1.residue_congr_mul _ (scalar_extension_condition_1.mem_field_of_mem_valuation_set h1) hq, map_mul, h3, one_mul] at this
lemma is_local_ring_bounded_inter (h : ProjectiveImageCriterion S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) : IsLocalRing ↥(BoundedProductRing E ev w ⊓ E.toSubring) := by
  have k : ∀ (f : ↥(BoundedProductRing E ev w ⊓ E.toSubring)) α, α ∈ mem_valuation_subring_of_over T → α ∈ E → α * f ∈ mem_valuation_subring_of_over T →
      w.valuation (val ev (α * f)) = 1 → IsUnit f := fun f α h1 h2 h4 e => by
    have pair_eq_code_of_equality : (f : L) ≠ 0 := fun c => by simp [c] at e
    exact IsUnit.of_mul_eq_one ⟨(f : L)⁻¹, ⟨α * f, h4, mul_mem h2 f.2.2, e, by rwa [mul_inv_cancel_right₀ pair_eq_code_of_equality]⟩,
      E.inv_mem f.2.2⟩ (Subtype.ext (mul_inv_cancel₀ pair_eq_code_of_equality))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  obtain ⟨α, h1, h2, h3, h4⟩ := f.2.1
  rcases (eval_mem_weight_filtration h w hw h4).eq_or_lt with e | e
  · exact .inl (k f α h1 h2 h4 e)
  · have : α * ((1 - f : ↥(BoundedProductRing E ev w ⊓ E.toSubring)) : L) = α - α * f := by push_cast; ring
    refine .inr (k _ α h1 h2 (this ▸ sub_mem h1 h4) ?_)
    rw [this, scalar_extension_condition_1.val_sub_1 _ (scalar_extension_condition_1.mem_field_of_mem_valuation_set h1) (scalar_extension_condition_1.mem_field_of_mem_valuation_set h4), Valuation.map_sub_eq_of_lt_left _ (h3 ▸ e), h3]
lemma aut_fix_coordinate (σ : L ≃ₐ[matrix_submodule T] L) (i : Fin (n + 1)) : σ (T i) = T i :=
  σ.commutes ⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
lemma map_mem_filtration_of_weight_le {O : ValuationSubring L} (hO : scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O) (i : Fin (n + 1)) : T i ∈ O := by
  simpa using (hO (MvPolynomial.X i)).1
lemma generator_mem_automorphism_locus {O : ValuationSubring L} (hO : scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O) (σ : L ≃ₐ[matrix_submodule T] L)
    (i : Fin (n + 1)) : T i ∈ exi_101 O σ := by
  change σ (T i) ∈ O
  rw [aut_fix_coordinate]; exact map_mem_filtration_of_weight_le hO i

variable [IsAlgClosed L] [FiniteDimensional (matrix_submodule T) E] {O : ValuationSubring L}
lemma transcendence_basis_derivation_estimate (H : scalar_extension_condition_1.valuation_power_relation_over_basis) (h : ProjectiveImageCriterion S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O)
    {f : L} (hE : f ∈ E) {k : ℕ} (hf : T 0 ^ k * f ∈ BoundedProductRing E ev w)
    (ht : ∀ σ : L ≃ₐ[matrix_submodule T] L, eval_valuation_subring_compatibility T E ev w (exi_101 O σ) → σ f ∈ O) : f ∈ BoundedProductRing E ev w := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  let φ : mem_valuation_subring_of_over T →+* w := (ev.comp (Subring.inclusion fun _ => scalar_extension_condition_1.mem_field_of_mem_valuation_set)).codRestrict w fun x => by
    have := eval_mem_weight_filtration h w hw x.2
    rw [scalar_extension_condition_1.val_of_cross_mul _ (scalar_extension_condition_1.mem_field_of_mem_valuation_set x.2)] at this
    exact (w.valuation_le_one_iff _).1 this
  have hm : ∀ (a : L) (ha : a ∈ mem_valuation_subring_of_over T), (⟨a, ha⟩ : mem_valuation_subring_of_over T) ∈ (IsLocalRing.maximalIdeal w).comap φ ↔
      w.valuation (val ev a) < 1 := fun a ha => by
    rw [scalar_extension_condition_1.val_of_cross_mul _ (scalar_extension_condition_1.mem_field_of_mem_valuation_set ha)]; exact w.valuation_lt_one_iff (φ ⟨a, ha⟩)
  have alg : Algebra.IsAlgebraic (matrix_submodule T) L := h.basis.isAlgebraic_field
  have : IsAlgClosure (matrix_submodule T) L := ⟨inferInstance, alg⟩
  obtain ⟨β, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := H n L T h.basis O E ((IsLocalRing.maximalIdeal w).comap φ) ⟨α * f, mul_mem h2 hE⟩ k
    inferInstance hO (by rw [mul_left_comm]; exact h4) fun ι hι => by
      let σ : L ≃ₐ[matrix_submodule T] L := AlgEquiv.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
      have e : ∀ b : E, σ b = ι b := fun b => ι.liftNormal_commutes L b
      have exists_rational_intertwiner_of_weight_vanishing : eval_valuation_subring_compatibility T E ev w (exi_101 O σ) := fun a ha adjoint_intertwining_eq c =>
        (hm a ha).1 (hι ⟨a, adjoint_intertwining_eq⟩ ha (e ⟨a, adjoint_intertwining_eq⟩ ▸ (valuation_comap_lt_one_iff_map_lt_one O _ a).1 c))
      rw [← e]
      change σ (α * f) ∈ O
      rw [map_mul]
      exact mul_mem (scalar_extension_condition_1.mem_valuation_intersection_iff.1 h1 _ (generator_mem_automorphism_locus hO σ) : α ∈ exi_101 O σ) (ht σ exists_rational_intertwiner_of_weight_vanishing)
  refine ⟨β * α, mul_mem shifted_commutator_sandwich_eq_zero h1, mul_mem β.2 h2, ?_, by rw [mul_assoc]; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
  rw [scalar_extension_condition_1.residue_congr_mul _ (scalar_extension_condition_1.mem_field_of_mem_valuation_set shifted_commutator_sandwich_eq_zero) (scalar_extension_condition_1.mem_field_of_mem_valuation_set h1), map_mul, h3, mul_one]
  exact le_antisymm (eval_mem_weight_filtration h w hw shifted_commutator_sandwich_eq_zero) (not_lt.1 fun c => mul_106 ((hm _ shifted_commutator_sandwich_eq_zero).2 c))
lemma projective_image_valuation (H : scalar_extension_condition_1.valuation_power_relation_over_basis) (h : ProjectiveImageCriterion S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O)
    {z q : L} (hz : z ∈ BoundedProductRing E ev w) (hq : q ∈ BoundedProductRing E ev w) (e : T 0 = z * q) {f : L} (hE : f ∈ E) {k : ℕ}
    (hf : z ^ k * f ∈ BoundedProductRing E ev w)
    (ht : ∀ σ : L ≃ₐ[matrix_submodule T] L, O.valuation (σ z) < 1 → eval_valuation_subring_compatibility T E ev w (exi_101 O σ) → σ f ∈ O) : f ∈ BoundedProductRing E ev w := by
  refine transcendence_basis_derivation_estimate H h hw hO hE (k := k) ?_ fun σ exists_rational_intertwiner_of_weight_vanishing => ?_
  · rw [e, mul_pow, mul_right_comm]; exact mul_mem hf (pow_mem hq k)
  · have le := bounded_product_ring_le (generator_mem_automorphism_locus hO σ) exists_rational_intertwiner_of_weight_vanishing
    rcases ((O.valuation_le_one_iff (σ z)).2 (le hz)).eq_or_lt with c | c
    · have := (O.valuation_le_one_iff (σ (z ^ k * f))).2 (le hf)
      rwa [map_mul, map_pow, map_mul, map_pow, c, one_pow, one_mul, O.valuation_le_one_iff] at this
    · exact ht σ c exists_rational_intertwiner_of_weight_vanishing
end

theorem valuation_extension_of_scalar_extension (H : scalar_extension_condition_1.valuation_power_relation_over_basis) : tripotent_valuation_extension_condition := by
  intro m n L _ _ _ S X Z T ξ ev N i₀ Q E _ O w ψ M h e h_le_963 h_loc_10922 h_loc_22907 hO hN hw ht
  have x : ∀ i, ξ i ∈ BoundedProductRing E ev w := fun i => mem_bounded_product_of_nat_mul hN (h.hs i).1
  have q := scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ x Q
  have z0 : ξ i₀ ≠ 0 := left_ne_zero_of_mul (e ▸ h.basis.1.ne_zero 0)
  have rational_box_approximation_of_definable_1 := pow_ne_zero M z0
  have := projective_image_valuation H h hw hO (x i₀) q e (div_mem h_loc_10922 (pow_mem h_le_963 M)) (k := M)
    (by rw [mul_div_cancel₀ _ rational_box_approximation_of_definable_1]; exact mem_bounded_product_ring h_loc_22907) fun σ c exists_rational_intertwiner_of_weight_vanishing => by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_div₀, map_pow,
        div_le_one₀ (pow_pos (by simpa [zero_lt_iff] using z0) M)]
      refine (ht σ c exists_rational_intertwiner_of_weight_vanishing).trans (pow_le_pow_left₀ zero_le' ?_ M)
      rw [← aut_fix_coordinate σ 0, e, map_mul, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (bounded_product_ring_le (generator_mem_automorphism_locus hO σ) exists_rational_intertwiner_of_weight_vanishing q))
  have r := valuation_le_of_section_mul h hw this (scalar_extension_condition_1.mem_field_of_mem_valuation_set h_loc_22907) (pow_mem (section_mem_of_projective_image h i₀) M) (div_mul_cancel₀ _ rational_box_approximation_of_definable_1)
  rwa [scalar_extension_condition_1.valuation_bound_of_curve_expansion _ (section_mem_of_projective_image h i₀), h.eval_eq_quadratic_remainder, map_pow] at r

theorem valuation_of_coordinate_field (finite_family_of_valuation_bound : bounded_intermediate_field_generators) (deg : height_bound_condition_3) (H : scalar_extension_condition_1.valuation_power_relation_over_basis) (sys : valuative_matrix_condition_2) : valuation_comparison_of_small_coordinate := by
  intro g M m n hM L _ _ _ I c₀ t τ τ' S X Z T ξ ev N l G v v' w O D hl ho ok gt z0 hN hw mm hO hz exists_rational_intertwiner_of_weight_vanishing ex
  have M0 : 0 < M := hM.2.1.choose_spec.1.1
  have h := D.mod
  obtain ⟨_, hs⟩ := finite_family_of_valuation_bound g M m n hM.1 M0
  obtain ⟨hζ, hU, -⟩ := hs L I c₀ S X Z T ξ ev N l G h D.two ho ok
  obtain ⟨_, hd⟩ := deg g M m n hM
  have fd := (hd L I c₀ S X Z T ξ ev N l G h D.two hl.pos ok).1
  obtain ⟨v2, infinite_place_nat_cast_5⟩ := valuation_eq_one_of_mul w.valuation (by simpa using valuation_nat_cast_eq_one_of_base_mem w.valuation 2) (valuation_nat_cast_eq_one_of_base_mem w.valuation N) hN
  have eq_of_power_products_eq : w.valuation ((2 ^ g * N : ℕ) : ℂ) = 1 := by push_cast; rw [map_mul, map_pow, v2, infinite_place_nat_cast_5]; simp
  have symmetric_shear_conjugation : 2 ^ g * N ≠ 0 := by have := h.pos; positivity
  have x : ∀ i, ξ i ∈ BoundedProductRing (G.K T ξ) ev w := fun i => mem_bounded_product_of_nat_mul infinite_place_nat_cast_5 (h.hs i).1
  have u1 : ∀ a, G.U a ∈ BoundedProductRing (G.K T ξ) ev w := fun a => mem_bounded_product_of_nat_mul eq_of_power_products_eq (by push_cast; exact (hU a).1)
  have mem_subfield_of_algebraic_sequence : ∀ a, G.U' a ∈ BoundedProductRing (G.K T ξ) ev w := fun a => mem_bounded_product_of_nat_mul eq_of_power_products_eq (by push_cast; exact (hU a).2)
  have bracket_quadratic_form_le : ∀ a, G.U a ∈ divisor_section_space_1 T := fun a => mem_of_nat_mul_mem symmetric_shear_conjugation (by push_cast; exact (hU a).1)
  have definable_formula_exists_arrays : ∀ a, G.U' a ∈ divisor_section_space_1 T := fun a => mem_of_nat_mul_mem symmetric_shear_conjugation (by push_cast; exact (hU a).2)
  have h_loc_6950 : ∀ i, ξ i ∈ G.K T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, G.U a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, rfl⟩))
  have e2 : ∀ a, G.U' a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have definable_of_reindexed_polynomials := section_mem_of_projective_image h
  rcases t with ⟨T', c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, pm, k, hk⟩ := ex rfl
    refine ⟨γ, pm, ⟨k, hk⟩, mm γ pm ⟨k, fun y => ?_⟩⟩
    have := valuation_eval_lt_one (map_mem_filtration_of_weight_le hO) exists_rational_intertwiner_of_weight_vanishing (sub_mem (u1 y) (mul_mem (pow_mem (x _) k) (mem_subfield_of_algebraic_sequence _)))
      (sub_mem (e1 y) (mul_mem (pow_mem (h_loc_6950 _) k) (e2 _))) (sub_mem (bracket_quadratic_form_le y) (mul_mem (pow_mem (definable_of_reindexed_polynomials _) k) (definable_formula_exists_arrays _))) (hk y)
    rwa [scalar_extension_condition_1.val_sub_1 _ (bracket_quadratic_form_le y) (mul_mem (pow_mem (definable_of_reindexed_polynomials _) k) (definable_formula_exists_arrays _)), scalar_extension_condition_1.residue_congr_mul _ (pow_mem (definable_of_reindexed_polynomials _) k) (definable_formula_exists_arrays _),
      scalar_extension_condition_1.valuation_bound_of_curve_expansion _ (definable_of_reindexed_polynomials _), h.eval_eq_quadratic_remainder, (gt.2 _).1, (gt.2 _).2] at this
  · obtain ⟨N', s, hs, padic_value_prime_zpow, hq⟩ := mm
    refine ⟨N', s, hs, padic_value_prime_zpow, fun a => ?_⟩
    obtain ⟨-, a0, -, -, -, int_109, hρ, -⟩ := D.ty
    obtain ⟨Q, -, complex_auxiliary_function_1⟩ := D.div
    obtain ⟨hτ, -, n0, -, -, rat⟩ := ok.loc
    obtain ⟨S0, is_compatible_lie_extension⟩ := doubled_coordinates_vanish sys hl.ne_zero hτ n0
    have S1 : DerivationEmbeddingInvariance (2 * l) G.ζ G.U := even_theta_relations_of_injective_map G.j G.j.injective (by
      simpa only [ok.root, fun a => (ok.sys a).1] using S0)
    have exists_symplectic_action_with_shift : vanishes_on_lifts (2 * l) G.U := fun a => (is_compatible_lie_extension a).imp fun m hm c => hm (by rw [← (ok.sys _).1, c, map_zero])
    have residue_subspace_element : ξ I.z ≠ 0 := fun c => z0 (by rw [← h.eval_eq_quadratic_remainder, c, scalar_extension_condition_1.place_val_zero])
    have := is_local_ring_bounded_inter (E := G.K T ξ) h hw
    let ι := {φ : G.K T ξ →ₐ[matrix_submodule T] L // ∃ σ : L ≃ₐ[matrix_submodule T] L, exists_residue_specialization (G.K T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      eval_valuation_subring_compatibility T (G.K T ξ) ev w (exi_101 O σ)}
    choose σ s1 s2 mul_vec_eq_zero_of_det_ne_zero using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, exists_rational_intertwiner_of_weight_vanishing⟩⟩
    obtain ⟨η, D', k, padic_field_derivation, f, f1, f2, pair_eq_code_of_equality, lie_generators_eq_smul⟩ := stable_field_bound S1 exists_symplectic_action_with_shift (by exact_mod_cast ho)
      (BoundedProductRing (G.K T ξ) ev w ⊓ (G.K T ξ).toSubring) two_ne_zero
      ⟨mem_bounded_product_of_nat_mul (k := 2) (by simpa using v2) (by simpa using one_mem (mem_valuation_subring_of_over T)), (G.K T ξ).inv_mem (ofNat_mem _ 2)⟩
      residue_subspace_element a0 (fun a => ⟨u1 a, e1 a⟩) (fun V hV c hc => by
        obtain ⟨c', e, he⟩ := theta_multiple_identity sys (dvd_trans (by norm_num) hM.1) M0 hl.ne_zero c
        have eq : G.U ((l : ℤ) • c) = G.ζ e * ξ (I.u c') := G.j.injective (by
          rw [map_mul, ok.root, (ok.sys _).1, he _ hτ _ n0, ← (rat c').1])
        have nz : c' ∉ Z' := fun m => hc (by rw [eq, int_109 c' m, mul_zero])
        refine ⟨a' c', ?_⟩
        rw [eq, map_mul, valuation_theta_factor_eq_one _ S1 (by have := hl.pos; omega), one_mul, ← map_pow, (hρ c' nz).1, map_mul, map_pow,
          valuation_eq_one_of_close_to_nonzero_scalar V (hV ⟨x _, h_loc_6950 _⟩) (hV ⟨x _, h_loc_6950 _⟩) (hρ c' nz).2, mul_one, zpow_natCast])
      (fun i : ι => exi_101 O (σ i)) (fun i => le_trans inf_le_left (bounded_product_ring_le (generator_mem_automorphism_locus hO _) (mul_vec_eq_zero_of_det_ne_zero i)))
      (fun i => (valuation_comap_lt_one_iff_map_lt_one O _ _).2 (s2 i)) (fun f k hf hi => by
        have even_coordinate_form : f ∈ G.K T ξ := by
          have := (G.K T ξ).div_mem hf.2 (pow_mem (h_loc_6950 I.z) k)
          rwa [mul_div_cancel_left₀ _ (pow_ne_zero k residue_subspace_element)] at this
        refine ⟨projective_image_valuation H h hw hO (x _) (scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ x Q) complex_auxiliary_function_1 even_coordinate_form hf.1 fun ρ c t => ?_, even_coordinate_form⟩
        have e : σ ⟨_, ρ, rfl, c, t⟩ f = ρ f := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c, t⟩) ⟨f, even_coordinate_form⟩
        rw [← e]; exact hi _) ((4 : ℤ) • a)
    have le := bounded_product_ring_le (map_mem_filtration_of_weight_le hO) exists_rational_intertwiner_of_weight_vanishing
    refine ⟨η, D', k, ⟨padic_field_derivation, ?_⟩, hq a η D' k ⟨padic_field_derivation, ?_⟩⟩
    · rw [← map_pow, ← lie_generators_eq_smul, map_mul, map_pow, valuation_eq_one_of_close_to_nonzero_scalar O (le f1.1) (le f2.1) (mul_inv_cancel₀ pair_eq_code_of_equality), one_mul]
    · have evr_100 := valuation_le_of_section_mul h hw f1.1 (pow_mem (bracket_quadratic_form_le _) D') (pow_mem (definable_of_reindexed_polynomials _) k) lie_generators_eq_smul
      have blm_100 := valuation_le_of_section_mul h hw f2.1 (pow_mem (definable_of_reindexed_polynomials I.z) k) (pow_mem (bracket_quadratic_form_le ((4 : ℤ) • a + (2 * l : ℤ) • η)) D')
        (by rw [← lie_generators_eq_smul, inv_mul_cancel_left₀ pair_eq_code_of_equality])
      have := le_antisymm evr_100 blm_100
      rwa [scalar_extension_condition_1.valuation_bound_of_curve_expansion _ (bracket_quadratic_form_le _), scalar_extension_condition_1.valuation_bound_of_curve_expansion _ (definable_of_reindexed_polynomials _), h.eval_eq_quadratic_remainder, (gt.2 _).1, map_pow, map_pow] at this

end SiegelGeometry.ArithmeticMatrixTheory
