import P.BoundedLatticePairs_M82344
import P.WittCoordinateLift_M25747
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex finite_scale_index.L finite_scale_index.BinaryPolynomial_1
open Lie (exists_integral_commutator_expansion)
section
variable {n : ℕ} {ι : Type} (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {U : RootCorootAxioms n} {L : IntegralLieBracket n}
def matrix_lattice_of_coprime_level (K : Type) [Field K] [CharZero K] : complex_coordinate_condition n K →ₗ[K] Matrix ι ι K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
theorem matrix_extension_rat_cast (K : Type) [Field K] [CharZero K] (x : complex_coordinate_condition n ℚ) : matrix_lattice_of_coprime_level ρ K (fun i => x i) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [matrix_lattice_of_coprime_level, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem rational_lattice_map_cast (x : complex_coordinate_condition n ℚ) : matrix_lattice_of_coprime_level ρ ℝ (cartier_operator_of_perfect_field x) = (ρ x).map Rat.cast := matrix_extension_rat_cast ρ ℝ x
theorem complex_matrix_lattice_eq_map_real (x : complex_coordinate_condition n ℝ) : matrix_lattice_of_coprime_level ρ ℂ (block_mem_lie_algebra_iff x) = (matrix_lattice_of_coprime_level ρ ℝ x).map ofReal := by
  ext a b; simp [matrix_lattice_of_coprime_level, Fintype.linearCombination_apply, Matrix.sum_apply, block_mem_lie_algebra_iff]
theorem complex_coordinates_of_rat (x : complex_coordinate_condition n ℚ) : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) = fun i => (x i : ℂ) := funext fun _ => ofReal_ratCast _
theorem block_mem_of_residue {x : complex_coordinate_condition n ℝ} : block_mem_lie_algebra_iff x ∈ exists_uniform_bound_of_small_sq_integral U ↔ x ∈ derivation_residue_set U :=
  ⟨fun h => mem_real_span_of_rational_duals.2 fun φ => mem_cell_iff_scaled_bounds.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
    fun h => mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem linear_map_mem_of_span {W : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : ∀ x ∈ U, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) ∈ W) : exists_uniform_bound_of_small_sq_integral U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem comp_aut_mem (τ : ℂ ≃+* ℂ) {x : complex_coordinate_condition n ℂ} (h : x ∈ exists_uniform_bound_of_small_sq_integral U) : τ ∘ x ∈ exists_uniform_bound_of_small_sq_integral U :=
  mem_cell_iff_scaled_bounds.2 fun φ => mem_cell_iff_scaled_bounds.1 h (φ ∘ₗ τ.toAddMonoidHom.toRatLinearMap)
theorem map_commutator_expansion_1 (τ : ℂ ≃+* ℂ) (x y : complex_coordinate_condition n ℂ) : τ ∘ exists_integral_commutator_expansion L ℂ x y = exists_integral_commutator_expansion L ℂ (τ ∘ x) (τ ∘ y) := funext fun i => by
  simp [exists_integral_commutator_expansion, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem complexify_ad_mul_vec_1 (u v : complex_coordinate_condition n ℝ) : block_mem_lie_algebra_iff (ad L ℝ u *ᵥ v) = exists_integral_commutator_expansion L ℂ (block_mem_lie_algebra_iff u) (block_mem_lie_algebra_iff v) := by rw [exists_integral_commutator_expansion, ad_complexification, complexify_mul_vec_1]
theorem commutator_mem_of_span {s : Set (complex_coordinate_condition n ℂ)} {W : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : ∀ x ∈ s, ∀ y ∈ s, exists_integral_commutator_expansion L ℂ x y ∈ W) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s, exists_integral_commutator_expansion L ℂ x y ∈ W := fun x a y b => by
  induction a using Submodule.span_induction with
  | mem x a => exact Submodule.span_le (p := W.comap (ad L ℂ x).mulVecLin).2 (fun z c => h x a z c) b
  | zero => rw [exists_integral_commutator_expansion, ad_zero_2, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ p q => rw [exists_integral_commutator_expansion, ad_add_3, add_mulVec]; exact add_mem p q
  | smul c _ _ p => rw [exists_integral_commutator_expansion, ad_smul_of_comm_ring, smul_mulVec]; exact W.smul_mem c p
end
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n}
theorem lie_subspace_of_subspace (h : D.Sub U) : Lie.Sub D.L (exists_uniform_bound_of_small_sq_integral U) := commutator_mem_of_span (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← complexify_ad_mul_vec_1, real_ad_rat]; exact block_mem_of_residue.2 (rational_cast_mem_real_span (h x a z b)))
theorem eigenvector_fixed_by_either_projector {z : complex_coordinate_condition D.n ℂ} {s : ℂ} (s1 : s * s = 1) (h : D.complex_structure_intertwine y *ᵥ z = (I * s) • z) : D.exi_101 y *ᵥ z = z ∨ D.pm y *ᵥ z = z := by
  refine (mul_self_eq_one_iff.1 s1).imp (fun e => ?_) fun e => ?_ <;> subst e <;>
    simp only [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul] <;>
    match_scalars <;> linear_combination -I_mul_I

section
variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {P : Type} [Ring P] [Algebra ℂ P]
  (j : complex_coordinate_condition D.n ℂ →ₗ[ℂ] P) (T : (ℂ ≃+* ℂ) → P →+* P) (T1 : ∀ τ x, T τ (j x) = j (τ ∘ x)) (t : D.ultrafilter_bounded U y)
  (hb : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, j (exists_integral_commutator_expansion D.L ℂ x z) = j x * j z - j z * j x)
  (hs : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, D.exi_101 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → j x ^ 2 = 0)
include fx T1 t hb hs
theorem square_zero_locus : exists_uniform_bound_of_small_sq_integral U = Submodule.span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | j x ^ 2 = 0} := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun _ a => a.1)
  generalize e : Submodule.span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | j x ^ 2 = 0} = W
  have m : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, j x ^ 2 = 0 → x ∈ W := fun x a b => e ▸ Submodule.subset_span ⟨a, b⟩
  have s := lie_subspace_of_subspace t.1.2.1
  have a1 : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, j x ^ 2 = 0 → ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, j z ^ 2 = 0 →
      z + exists_integral_commutator_expansion D.L ℂ x z + (2 : ℂ)⁻¹ • exists_integral_commutator_expansion D.L ℂ x (exists_integral_commutator_expansion D.L ℂ x z) ∈ W := fun x a b z c d => by
    refine m _ (add_mem (add_mem c (s x a z c)) (Submodule.smul_mem _ _ (s x a _ (s x a z c)))) ?_
    rw [map_add, map_add, map_smul, hb x a _ (s x a z c), hb x a z c]
    generalize j x = X, j z = Z at b d
    rw [show X * (X * Z - Z * X) - (X * Z - Z * X) * X = (2 : ℂ) • -(X * Z * X) by
      rw [two_smul]; linear_combination (norm := noncomm_ring) b * Z + Z * b, inv_smul_smul₀ two_ne_zero]
    linear_combination (norm := noncomm_ring) (1 + X) * d * (1 - X) - (1 + X) * Z * b * Z * (1 - X)
  have w : Lie.Sub D.L W := fun x a z b => commutator_mem_of_span (by
    rintro x ⟨a, b⟩ z ⟨c, d⟩
    have := W.smul_mem 2⁻¹ (sub_mem (a1 x a b z c d) (a1 (-x) (neg_mem a) (by rw [map_neg, neg_sq, b]) z c d))
    simp only [exists_integral_commutator_expansion, ad_neg_2, neg_mulVec, mulVec_neg, neg_neg] at this ⊢
    convert this using 1; module) x (e ▸ a) z (e ▸ b)
  obtain ⟨U', u⟩ : ∃ U' : RootCorootAxioms D.n, ∀ x, x ∈ U' ↔ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [complex_coordinates_of_rat]; rfl⟩
  have d : W ≤ exists_uniform_bound_of_small_sq_integral U' := bounded_generated_family_transfer fx (fun τ x a => by
    rw [← e] at a
    induction a using Submodule.span_induction with
    | mem x a => exact m _ (comp_aut_mem τ a.1) (by rw [← T1, ← map_pow, a.2, map_zero])
    | zero => rw [show τ ∘ (0 : complex_coordinate_condition D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ a b => exact (show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _) ▸ add_mem a b
    | smul c x _ a => exact (show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _) ▸ W.smul_mem _ a)
    fun q a => by rw [← complex_coordinates_of_rat] at a ⊢; exact block_mem_of_residue.2 (rational_cast_mem_real_span ((u q).2 a))
  refine linear_map_mem_of_span fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => block_mem_of_residue.1 (d ?_)) a)
  · rw [← real_ad_rat, complexify_ad_mul_vec_1]; exact w _ ((u x).1 a) _ ((u z).1 b)
  have k : ∀ s : ℂ, s * s = 1 → block_mem_lie_algebra_iff x - (I * s) • block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ x) ∈ W := fun s s1 => by
    have c := sub_mem (block_mem_of_residue.2 a.1) (Submodule.smul_mem _ (I * s) (block_mem_of_residue.2 (ad_mem_of_mem_derivation_residue t.1.2.2 x a.1)))
    refine m _ c (hs _ c (eigenvector_fixed_by_either_projector s1 ?_))
    rw [IsHypersurfacePresentation.complex_structure_intertwine, mulVec_sub, mulVec_smul, ad_complexification, ← complexify_mul_vec_1, ← complexify_mul_vec_1, ad_sq_eq_neg t.1.1 a.2,
      show block_mem_lie_algebra_iff (-x) = -block_mem_lie_algebra_iff x from funext fun _ => ofReal_neg _]
    match_scalars
    · linear_combination s * s * I_mul_I - s1
    · ring
  convert W.smul_mem 2⁻¹ (add_mem (k 1 (one_mul 1)) (k (-1) (by simp))) using 1; module
theorem bijective_algebra_map_correspondence (adjoint_translation_formula : ∀ τ (c : ℂ) a, T τ (c • a) = τ c • T τ a) : ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] transform_compatible m ℚ)
    (v₀ : Fin m → ℂ) (Λ : Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U) →ₐ[ℂ] transform_compatible m ℂ), Function.Bijective (fun a => Λ a *ᵥ v₀) ∧
      ∀ x (h : x ∈ exists_uniform_bound_of_small_sq_integral U), matrix_lattice_of_coprime_level ρ ℂ x = Λ ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := by
  classical
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_linearIndependent ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | j x ^ 2 = 0}
  rw [← square_zero_locus fx j T T1 t hb hs] at s2
  have := mul_vec_eq_zero_of_det_ne_zero.setFinite.fintype
  have k : Fintype.card s ≤ D.n := by simpa using mul_vec_eq_zero_of_det_ne_zero.fintype_card_le_finrank
  have valuation_threshold_1 : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, j x ∈ Submodule.span ℂ (Set.range fun i : s => j i) := fun x a => by
    rw [← Set.image_eq_range, ← Submodule.map_span, s2]; exact ⟨x, a, rfl⟩
  have le : (Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U)).toSubmodule ≤ _ := fun a h => adjoin_mem_span_bounded_words (x := fun i : s => j i) (e := 1)
    (fun i l => by rw [← hb _ (s1 i.2).1 _ (s1 l.2).1]; exact valuation_threshold_1 _ (lie_subspace_of_subspace t.1.2.1 _ (s1 i.2).1 _ (s1 l.2).1))
    (fun i => by rw [(s1 i.2).2]; exact zero_mem _)
    (Algebra.adjoin_le (by rintro _ ⟨x, a, rfl⟩; exact Algebra.span_le_adjoin _ _ (valuation_threshold_1 x a)) h)
  have pair_eq_code_of_equality := Module.Finite.span_of_finite ℂ (Set.finite_range fun f : Fin (Fintype.card s * 1) → Option s =>
    (List.ofFn fun l => (f l).elim 1 fun i : s => j i).prod)
  have : FiniteDimensional ℂ (Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U)) := Submodule.finiteDimensional_of_le le
  have rk : Module.finrank ℂ (Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U)) ≤ (D.n + 1) ^ D.n :=
    ((Submodule.finrank_mono le).trans (finrank_range_le_card _)).trans (by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, mul_one]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k))
  have q : ∀ τ x, T τ (j (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x))) = j (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) := fun τ x => by
    rw [T1, complex_coordinates_of_rat]; congr 1; exact funext fun _ => map_ratCast τ _
  let j' : exists_uniform_bound_of_small_sq_integral U →ₗ[ℂ] Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U) := (j ∘ₗ (exists_uniform_bound_of_small_sq_integral U).subtype).codRestrict
    (Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U)).toSubmodule fun x => Algebra.subset_adjoin ⟨x, x.2, rfl⟩
  obtain ⟨R, hR⟩ := j'.exists_extend
  replace hR : ∀ x (h : x ∈ exists_uniform_bound_of_small_sq_integral U), R x = ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := fun x h => LinearMap.congr_fun hR ⟨x, h⟩
  obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_linearIndependent ℂ {a : Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U) | ∀ τ, T τ a = a}
  have top : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : F → _)) := by
    rw [Subtype.range_coe, f2]
    have g : ∀ a : Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U), (∀ τ, T τ a = a) →
      a ∈ Submodule.span ℂ {a : Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U) | ∀ τ, T τ a = a} := fun a h => Submodule.subset_span h
    rintro ⟨a, h⟩ -
    induction h using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨x, h, rfl⟩ := h
      rw [← hR x h]
      refine Submodule.mem_comap.1 (linear_map_mem_of_span (fun x a => Submodule.mem_comap.2 (g _ fun τ => ?_)) h)
      rw [hR _ (block_mem_of_residue.2 (rational_cast_mem_real_span a))]; exact q τ x
    | algebraMap r =>
      have := Submodule.smul_mem _ r (g 1 fun τ => map_one (T τ))
      rwa [← Algebra.algebraMap_eq_smul_one] at this
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b =>
      have := Submodule.mul_mem_mul a b
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨a, c, b, d, rfl⟩ τ
      exact (map_mul (T τ) _ _).trans (congrArg₂ _ (c τ) (d τ))
  have := map_ring_bifiltration_exp_mul_exp.setFinite.fintype
  obtain ⟨b, evr_100⟩ : ∃ b : Module.Basis (Fin (Fintype.card F)) ℂ (Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U)), ∀ i τ, T τ (b i) = b i :=
    ⟨(Module.Basis.mk map_ring_bifiltration_exp_mul_exp top).reindex (Fintype.equivFin F), fun i => by
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact f1 (Subtype.prop _)⟩
  have definable_coordinate_bounds : ∀ a : Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U), (∀ τ, T τ a = a) → ∀ i, ∃ r : ℚ, (r : ℂ) = b.repr a i := fun a h i =>
    fx _ fun τ => by
      have : ∑ i, τ (b.repr a i) • b i = a := Subtype.ext (by
        conv_rhs => rw [← h τ, ← b.sum_repr a]
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, adjoint_translation_formula, evr_100])
      conv_rhs => rw [← this, b.repr_sum_self]
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  refine ⟨_, map_ring_bifiltration_exp_mul_exp.fintype_card_le_finrank.trans rk, φ.mapMatrix ∘ₗ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R).restrictScalars ℚ ∘ₗ
    (Algebra.linearMap ℚ ℂ).compLeft _, b.repr 1, Algebra.leftMulMatrix b, ?_, fun x h => ?_⟩
  · simp only [Algebra.leftMulMatrix_mulVec_repr, mul_one]; exact b.equivFun.bijective
  rw [← hR x h]
  refine linear_map_mem_of_span (W := LinearMap.eqLocus _ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R)) (fun x a => ?_) h
  rw [LinearMap.mem_eqLocus, complex_coordinates_of_rat, matrix_extension_rat_cast]
  ext r s
  change (φ (Algebra.leftMulMatrix b (R fun i => x i) r s) : ℂ) = Algebra.leftMulMatrix b (R fun i => x i) r s
  obtain ⟨c, e⟩ := definable_coordinate_bounds (R (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) * b s) (fun τ => by
    rw [hR _ (block_mem_of_residue.2 (rational_cast_mem_real_span a))]; exact (map_mul (T τ) _ _).trans (congrArg₂ _ (q τ x) (evr_100 s τ))) r
  rw [Algebra.leftMulMatrix_eq_repr_mul, ← complex_coordinates_of_rat, ← e]
  exact congrArg _ (LinearMap.congr_fun hφ c)
end

def exists_ring_maps_with_nilpotent_images {m : ℕ} (τ : ℂ ≃+* ℂ) (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ) : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ where
  toFun x := τ.symm.mapMatrix (σ (τ ∘ x))
  map_add' x z := by rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, map_add, map_add]
  map_smul' c x := by
    rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, map_smul]; ext; simp
theorem image_of_valuation_refinement {m : ℕ} (τ : ℂ ≃+* ℂ) {σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ} (h : is_subalgebra_orbit_image y U σ) : is_subalgebra_orbit_image y U (exists_ring_maps_with_nilpotent_images τ σ) := fun x a =>
  ⟨fun z b => by
    change τ.symm.mapMatrix (σ (τ ∘ _)) = _
    rw [map_commutator_expansion_1, (h _ (comp_aut_mem τ a)).1 _ (comp_aut_mem τ b), map_sub, map_mul, map_mul]; rfl, fun p τ' => by
    change τ.symm.mapMatrix (σ ((τ'.trans τ) ∘ x)) ^ 2 = 0
    rw [← map_pow, (h x a).2 p, map_zero]⟩
theorem exists_etale_algebra_of_polynomials (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.ultrafilter_bounded U y) :
    ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] transform_compatible m ℚ) (v₀ : Fin m → ℂ), is_subalgebra_orbit_image y U (matrix_lattice_of_coprime_level ρ ℂ) ∧
      Set.BijOn (fun A : transform_compatible m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (matrix_lattice_of_coprime_level ρ ℂ '' exists_uniform_bound_of_small_sq_integral U)) Set.univ ∧
      ∀ m' (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m' ℂ), is_subalgebra_orbit_image y U σ →
        ∃ f : Algebra.adjoin ℂ (matrix_lattice_of_coprime_level ρ ℂ '' exists_uniform_bound_of_small_sq_integral U) →ₐ[ℂ] transform_compatible m' ℂ, ∀ x (h : x ∈ exists_uniform_bound_of_small_sq_integral U), f ⟨_, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ = σ x := by
  let S := Σ m, {σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ // is_subalgebra_orbit_image y U σ}
  let j : complex_coordinate_condition D.n ℂ →ₗ[ℂ] ∀ s : S, transform_compatible s.1 ℂ := LinearMap.pi fun s => s.2.1
  have hb : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, j (exists_integral_commutator_expansion D.L ℂ x z) = j x * j z - j z * j x := fun x a z b =>
    funext fun s => (s.2.2 x a).1 z b
  obtain ⟨m, hm, ρ, v₀, Λ, l1, exists_square_decomposition_of_quartic⟩ := bijective_algebra_map_correspondence fx j (fun τ => RingHom.pi fun s => τ.toRingHom.mapMatrix.comp
      (Pi.evalRingHom (fun s : S => transform_compatible s.1 ℂ) ⟨s.1, exists_ring_maps_with_nilpotent_images τ s.2.1, image_of_valuation_refinement τ s.2.2⟩))
    (fun τ x => funext fun s => Matrix.ext fun _ _ => τ.apply_symm_apply _) t hb
    (fun x a p => funext fun s => (s.2.2 x a).2 p (.refl ℂ)) fun τ c a => funext fun s => Matrix.ext fun _ _ => map_mul τ _ _
  have i : Function.Injective Λ := fun a b e => l1.1 (congrArg (· *ᵥ v₀) e)
  have e : Algebra.adjoin ℂ (matrix_lattice_of_coprime_level ρ ℂ '' exists_uniform_bound_of_small_sq_integral U) = Λ.range := by
    rw [← Algebra.map_top, ← Algebra.adjoin_adjoin_coe_preimage, AlgHom.map_adjoin]
    congr 1; ext A
    exact ⟨fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, (exists_square_decomposition_of_quartic x a).symm.trans b⟩,
      fun ⟨_, ⟨x, a, b⟩, c⟩ => ⟨x, a, (exists_square_decomposition_of_quartic x a).trans ((congrArg Λ (Subtype.ext b)).trans c)⟩⟩
  refine ⟨m, hm, ρ, v₀, fun x a => ⟨fun z b => ?_, fun p τ => ?_⟩, ?_, fun m' σ h => ⟨((Pi.evalAlgHom ℂ (fun s : S => transform_compatible s.1 ℂ)
    ⟨m', σ, h⟩).comp (Subalgebra.val _)).comp ((AlgEquiv.ofInjective Λ i).symm.toAlgHom.comp (Subalgebra.inclusion e.le)),
    fun x a => ?_⟩⟩
  · rw [exists_square_decomposition_of_quartic x a, exists_square_decomposition_of_quartic z b, exists_square_decomposition_of_quartic _ (lie_subspace_of_subspace t.1.2.1 x a z b), ← map_mul, ← map_mul, ← map_sub]
    exact congrArg Λ (Subtype.ext (hb x a z b))
  · rw [exists_square_decomposition_of_quartic _ (comp_aut_mem τ a), ← map_pow, ← map_zero Λ]
    exact congrArg Λ (Subtype.ext (funext fun s => (s.2.2 x a).2 p τ))
  · rw [e]
    refine ⟨fun _ _ => trivial, ?_, fun v _ => ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h; exact congrArg Λ (l1.1 h)
    · obtain ⟨a, h⟩ := l1.2 v; exact ⟨_, ⟨a, rfl⟩, h⟩
  · exact congrArg (fun a : Algebra.adjoin ℂ (j '' exists_uniform_bound_of_small_sq_integral U) => a.1 ⟨m', σ, h⟩)
      ((AlgEquiv.ofInjective Λ i).symm_apply_eq.2 (Subtype.ext (exists_square_decomposition_of_quartic x a) :
        Subalgebra.inclusion e.le ⟨_, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩ = AlgEquiv.ofInjective Λ i ⟨j x, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩))

end finite_scale_index.ClosedProjectiveEmbedding
