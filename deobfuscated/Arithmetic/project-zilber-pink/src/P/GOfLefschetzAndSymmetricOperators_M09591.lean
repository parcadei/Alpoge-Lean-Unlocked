import P.OperatorMulEqOfCommutators_M10720
import P.NotCountableImageBall_M88619
import P.ArithmeticAction_M96474

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.IntermediateRingOfIntegers
open Matrix Finset NumberField IntermediateField Polynomial ArithmeticRepresentations NumberFieldPrimes IntegralMatrix AnalyticFieldExtensions_3
open Module (finrank)
open E (Equ_100)
open indexed_polynomial_row (satisfies_polynomial_system_1)
open polynomial_differentiation_condition_1 (com_124)

def chain_of_injective_reindexing : Equ_100 := (RingHom.eqLocusField (starRingEnd ℂ) (RingHom.id ℂ)).toIntermediateField fun x => map_ratCast (starRingEnd ℂ) x
theorem finite_adjoin_degree_bound (d : ℕ) (S : Finset ℂ) (h : ∀ a ∈ S, IsIntegral ℚ a ∧ (minpoly ℚ a).natDegree ≤ d) :
    finrank ℚ (adjoin ℚ (S : Set ℂ)) ≤ d ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [coe_empty, adjoin_empty, IntermediateField.finrank_bot]; exact le_rfl
  | insert a S m k =>
    rw [coe_insert, Set.insert_eq, adjoin_union, card_insert_of_notMem m, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h a (mem_insert_self _ _)).1).trans_le (h a (mem_insert_self _ _)).2)
      (k fun b o => h b (mem_insert_of_mem o)))
theorem adjoin_bound_of_root {P : ℚ[X]} {d : ℕ} (h : P.natDegree ≤ d) : FiniteDimensional ℚ (adjoin ℚ (P.rootSet ℂ)) ∧
    finrank ℚ (adjoin ℚ (P.rootSet ℂ)) ≤ (d + 1) ^ d := by
  have k : ∀ a ∈ P.rootSet ℂ, IsIntegral ℚ a := fun a m => (isAlgebraic_of_mem_rootSet m).isIntegral
  refine ⟨finiteDimensional_adjoin k, ?_⟩
  rw [← Set.coe_toFinset (P.rootSet ℂ)]
  refine (finite_adjoin_degree_bound (d + 1) _ fun a m => ⟨k a (Set.mem_toFinset.1 m), (natDegree_le_of_dvd (minpoly.dvd _ _ (mem_rootSet.1
    (Set.mem_toFinset.1 m)).2) (mem_rootSet.1 (Set.mem_toFinset.1 m)).1).trans (by omega)⟩).trans (Nat.pow_le_pow_right d.succ_pos ?_)
  rw [← Set.ncard_eq_toFinset_card']
  exact (ncard_rootSet_le P ℂ).trans h
theorem integral_coordinate_specialization (F : Equ_100) [FiniteDimensional ℚ F] : ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ finrank ℚ F ∧ ∀ σ, ∃ τ ∈ s, characters_agree_on_domain F σ τ := by
  have : NumberField F := ⟨⟩
  choose f hf using indexed_polynomial_row.EventuallyRingHom.exists_complex_automorphism_between_embeddings F.val.toRingHom
  classical
  exact ⟨univ.image f, card_image_le.trans_eq (Embeddings.card F ℂ), fun σ => ⟨_, mem_image_of_mem _
    (mem_univ (σ.toRingHom.comp F.val.toRingHom)), fun z m => (hf (σ.toRingHom.comp F.val.toRingHom) ⟨z, m⟩).symm⟩⟩
theorem gen (F : Equ_100) [FiniteDimensional ℚ F] : ∃ H : ℕ, F ≤ adjoin ℚ {z ∈ F | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H} := by
  have : NumberField F := ⟨⟩
  obtain ⟨H, hH⟩ := exists_nat_ge (∑ i, house (integralBasis F i))
  refine ⟨H, fun z m => ?_⟩
  have := congrArg F.val ((integralBasis F).sum_repr ⟨z, m⟩)
  rw [map_sum] at this
  refine (show _ = z from this) ▸ sum_mem fun i _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _
    ⟨Subtype.property _, map_isIntegral_int F.val (integralBasis_apply F i ▸ RingOfIntegers.isIntegral_coe _), fun σ =>
      (norm_embedding_le_house _ (σ.toRingHom.comp F.val.toRingHom)).trans ((single_le_sum (f := fun i => house (integralBasis F i))
        (fun _ _ => house_nonneg _) (mem_univ i)).trans hH)⟩)
theorem mat_110 {r : ℚ} (h : IsIntegral ℤ (r : ℂ)) : ∃ y : ℤ, (y : ℚ) = r :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 h)
theorem is_integral_complex_i : IsIntegral ℤ Complex.I := ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 two_ne_zero, by simp⟩
theorem gaussian_unit_pow_ne_one {k : ℕ} (hk : 0 < k) : ((3 + 4 * Complex.I) / 5) ^ k ≠ 1 := fun e => by
  have := IsIntegral.of_pow (R := ℤ) hk (e ▸ isIntegral_one)
  obtain ⟨y, hy⟩ := mat_110 (r := 6 / 5) (by
    convert this.add (map_isIntegral_int (starRingEnd ℂ) this) using 1
    simp only [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_I]; push_cast; ring)
  have : (5 * y : ℤ) = 6 := by exact_mod_cast (by rw [hy]; norm_num : (5 * y : ℚ) = 6)
  omega
theorem analytic_condition_adjoin_imaginary {L : Equ_100} (c : Lie.complex_matrix_function_condition L) : Lie.complex_matrix_function_condition (L ⊔ ℚ⟮Complex.I⟯) := by
  have := c.1
  have := adjoin.finiteDimensional (K := ℚ) is_integral_complex_i.tower_top
  have k : ∀ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := fun σ =>
    mul_self_eq_mul_self_iff.1 (by rw [← map_mul, Complex.I_mul_I, map_neg, map_one])
  refine ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m => ⟨map_mem_sup (fun z m => (c.2.2 σ z m).1)
    ((adjoin_simple_le_iff (K := ℚ⟮Complex.I⟯.comap σ.toRingHom.toRatAlgHom)).2 ?_) z m,
    characters_agree_on_sup (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2) ((adjoin_simple_le_iff
      (K := (RingHom.eqLocusField (starRingAut.trans σ).toRingHom (σ.trans starRingAut).toRingHom).toIntermediateField fun x =>
        (map_ratCast _ x).trans (map_ratCast _ x).symm)).2 ?_) z m⟩⟩
  · change σ Complex.I ∈ ℚ⟮Complex.I⟯
    rcases k σ with e | e <;> rw [e]
    exacts [mem_adjoin_simple_self _ _, neg_mem (mem_adjoin_simple_self _ _)]
  · change σ (star Complex.I) = star (σ Complex.I)
    rcases k σ with e | e <;> simp [e]
theorem valuation_le_of_nat_abs_dvd (pl : kernel_generator_valuation_condition_1) (v : Val ℂ) {a : ℤ} {q : ℕ} (h : a.natAbs ∣ q) : v.ν q ≤ v.ν a := by
  obtain ⟨k, e⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 h)
  rw [← Int.cast_natCast, e, Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.ν.nonneg _) ((pl 2).2.1 v _ (isIntegral_intCast k))
theorem affine_relations_of_det_dvd (pl : kernel_generator_valuation_condition_1) (v : Val ℂ) (D : IsHypersurfacePresentation) {c q : ℕ} (q0 : 0 < q) (h : D.n + 2 ≤ c)
    (d : (2 * c).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs ∣ q) : AffineRelationSystem D.L v c (v.ν q)⁻¹ := ⟨h, by
  have := valuation_le_of_nat_abs_dvd pl v (a := (2 * c).factorial * (scaled_mul_mem_filtration D.L ℤ).det) (q := q) (by rwa [Int.natAbs_mul, Int.natAbs_natCast])
  rwa [le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne')), mul_one, ← Adj_101.map_scaled_filtration (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← Int.cast_natCast (Nat.factorial _), eq_intCast, ← Int.cast_mul]⟩
theorem g_of_lefschetz_and_symmetric_operators (pl : kernel_generator_valuation_condition_1) (v : Val ℂ) {n n' g m p j q : ℕ} {ψ : Matrix (Fin n') (Fin n) ℂ} {e : transform_compatible n' ℂ} {π : transform_compatible n ℂ} (q0 : 0 < q)
    (d : m * g ∣ q) (p1 : v.ν p = 1) (eval_product_coeff_relation : e * e = e) (r : LinearMap.range ψ.mulVecLin = LinearMap.range e.mulVecLin) (z : inv_smul_labelled_row_array m e)
    (h : ∀ a, satisfies_polynomial_system_1 (ψ *ᵥ a) → satisfies_polynomial_system_1 (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)) (y : complex_coordinate_condition n ℂ) (s : ℝ) (s0 : 0 ≤ s) (k : Ari_100 v s (ψ *ᵥ y)) :
    Ari_100 v ((v.ν q)⁻¹ * s) (ψ *ᵥ π *ᵥ y) := fun i => by
  choose a ha using fun k => r.ge ⟨(m : ℂ) • Pi.single k 1, rfl⟩
  replace ha : ∀ k, ψ *ᵥ a k = e *ᵥ (m : ℂ) • Pi.single k 1 := ha
  have e1 : e *ᵥ ψ *ᵥ y = ψ *ᵥ y := let ⟨x, o⟩ := r.le ⟨y, rfl⟩
    (congrArg (e *ᵥ ·) o).symm.trans ((mulVec_mulVec x e e).trans (eval_product_coeff_relation.symm ▸ o))
  have com_109 : (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) i = 0 := by_contra fun o => by
    have := h (((1 / 2 : ℚ) / (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) i : ℂ) •
      ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) (fun i => by
      simp only [mulVec_smul, mulVec_sub, mulVec_sum, ha, smul_comm _ (m : ℂ), ← smul_sum]
      simp only [← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ', e1, sub_self, smul_zero]
      exact isIntegral_zero) i
    rw [mulVec_smul, mulVec_smul, smul_comm, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ o] at this
    obtain ⟨y, hy⟩ := mat_110 this
    have : (2 * y : ℤ) = 1 := by exact_mod_cast (by rw [hy]; norm_num : (2 * y : ℚ) = 1)
    omega
  simp only [mulVec_sub, mulVec_smul, mulVec_sum, smul_sub, smul_sum, Pi.sub_apply, Finset.sum_apply, sub_eq_zero,
    smul_comm _ ((ψ *ᵥ y) _)] at com_109
  have := log_sum_le_weighted_fibre_sum (v := v) univ s0 fun x _ => (map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) ((pl 2).2.1 v _
    (h (a x) (fun l => by simpa [ha, mulVec_smul] using z l x) i))).trans (k x))
  rw [le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))]
  refine le_trans ?_ ((congrArg v.ν com_109).trans_le this)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Nat.cast_mul, Nat.cast_pow, map_pow, p1, one_pow, mul_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa [mul_comm] using valuation_le_of_nat_abs_dvd pl v (a := (m * g : ℕ)) d) (v.ν.nonneg _)

set_option maxHeartbeats 800000 in
theorem exists_injective_matrix_extension (polynomial_relation_of_integral : hypersurface_size_condition) (eq_zero_of_pairing_zero : sized_field_descent_condition) (psi : sized_presentation_condition) (minpoly_eq_of_monic_irreducible : scalar_extension_property) (van_200 : scalar_extension_hypothesis) (pl : kernel_generator_valuation_condition_1) : hypersurface_size_condition_2 := by
  intro D D' h_loc_14320
  obtain ⟨c₁, polynomial_relation_of_integral⟩ := polynomial_relation_of_integral D h_loc_14320
  obtain ⟨c₂, eq_zero_of_pairing_zero⟩ := eq_zero_of_pairing_zero D
  obtain ⟨c₃, F₀, f₀, t₀, psi⟩ := psi D D'
  obtain ⟨c₄, minpoly_eq_of_monic_irreducible⟩ := minpoly_eq_of_monic_irreducible
  obtain ⟨d, hd⟩ : ∃ d, d = (D.n + 1) ^ D.n := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ x, x = d * finrank ℚ ℚ⟮Complex.I⟯ * finrank ℚ F₀ := ⟨_, rfl⟩
  refine ⟨D.n + D'.n + 2 + d' * d + d' * c₄, fun c hc f => ?_⟩
  obtain ⟨F', f', hf, t', minpoly_eq_of_monic_irreducible⟩ := minpoly_eq_of_monic_irreducible f
  have := adjoin.finiteDimensional (K := ℚ) is_integral_complex_i.tower_top
  obtain ⟨H, hH⟩ := gen (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F'))
  obtain ⟨h_loc_8047, van_200⟩ := van_200 (d' * finrank ℚ F')
  obtain ⟨k, hk⟩ : ∃ x, x = (2 * c).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ x, x = (2 * c).factorial * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs := ⟨_, rfl⟩
  obtain ⟨a₁, h₁⟩ : ∃ x, x = (c₁ + (H + 2) + 1) * h_loc_8047 := ⟨_, rfl⟩
  obtain ⟨a₂, h₂⟩ : ∃ x, x = c₁ + (c₁ + 1 + 1) * c₂ + (c₃ + 3) + k + k' + 5 + (a₁ + a₁ + 1) := ⟨_, rfl⟩
  refine ⟨(d' + 1) * finrank ℚ F', a₂ * 11, fun P => ?_⟩
  by_cases hP : P.natDegree ≤ D.n
  swap
  · exact ⟨F', ⟨⟩, Nat.le_mul_of_pos_left _ d'.succ_pos, hf, fun y U t E x 𝔱 δ e h =>
      let ⟨_, _, _, _, o, _⟩ := polynomial_relation_of_integral y U t E x 𝔱 δ h; (hP (e ▸ o)).elim⟩
  obtain ⟨semiring_polynomial, h_loc_4849⟩ := adjoin_bound_of_root hP
  obtain ⟨L, hL⟩ : ∃ L : Equ_100, L = adjoin ℚ (P.rootSet ℂ) ⊔ ℚ⟮Complex.I⟯ ⊔ F₀ := ⟨_, rfl⟩
  have fL : FiniteDimensional ℚ L := hL ▸ inferInstance
  have real_linear_combination : finrank ℚ L ≤ d' := hL ▸ hd' ▸ (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul_right _ (hd ▸ h_loc_4849))))
  have fr : FiniteDimensional ℚ ↥(L ⊓ chain_of_injective_reindexing) := .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left)
  have h_loc_4085 := (finrank_sup_le L F').trans (Nat.mul_le_mul_right _ real_linear_combination)
  have h_le_4921 : L ⊓ chain_of_injective_reindexing ⊔ F' ≤ L ⊔ F' := sup_le_sup_right inf_le_left _
  have h_loc_12618 : NumberField ↥(L ⊓ chain_of_injective_reindexing ⊔ F') := ⟨⟩
  have h_loc_8997 : NumberField ↥(L ⊔ F') := ⟨⟩
  have padic_prime_ideal : NumberField ↥(L ⊔ (L ⊓ chain_of_injective_reindexing ⊔ F')) := ⟨⟩
  refine ⟨L ⊓ chain_of_injective_reindexing ⊔ F', h_loc_12618, ((finrank_le_of_le_right h_le_4921).trans h_loc_4085).trans (Nat.mul_le_mul_right _ d'.le_succ),
    hf.trans (finrank_le_of_le_right le_sup_right), fun y U t E x 𝔱 δ component_mul_projection_apply tr => ?_⟩
  subst component_mul_projection_apply
  obtain ⟨R, q₁, b₁, definable_coordinate_bounds, -, hχ⟩ := polynomial_relation_of_integral y U t E x 𝔱 δ tr
  have residue_polynomial_1 : adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ L := hL ▸ le_sup_left.trans le_sup_left
  have transform_generated_degree : ∀ (K : Equ_100) [NumberField K], K ≤ L ⊔ F' → (discr K).natAbs ≤ (E + 2) ^ a₁ := fun K _ l =>
    (van_200 _ K {z ∈ L ⊔ F' | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ (q₁ + H : ℕ)} _ h_loc_4085 (le_antisymm (by
      have e : L ⊔ F' = adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ⊔ (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F')) := by rw [hL, sup_assoc, sup_assoc]
      refine e.trans_le (sup_le (adjoin_le_iff.2 fun χ m => ?_) (hH.trans (adjoin.mono _ _ _ fun z m =>
        ⟨(le_sup_right.trans e.ge) m.1, m.2.1, fun σ => (m.2.2 σ).trans (Nat.cast_le.2 (by omega))⟩)))
      rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 definable_coordinate_bounds.pt.2.1.ne') χ]
      refine mul_mem (inv_mem (_root_.natCast_mem _ _)) (subset_adjoin _ _ ⟨mul_mem (_root_.natCast_mem _ _) ((residue_polynomial_1.trans le_sup_left)
        (subset_adjoin _ _ m)), (hχ χ m).1, fun σ => ?_⟩)
      rw [map_mul, map_natCast, norm_mul, (hχ (σ χ) (rootSet_mapsTo σ.toRingHom.toRatAlgHom m)).2, mul_one, Complex.norm_natCast]
      exact Nat.cast_le.2 (by omega)) (adjoin_le_iff.2 fun z m => m.1)) l fun z m => m.2).trans
        (h₁ ▸ pow_le_span_bounded_monomials ((add_assoc q₁ H 2).trans_le (add_le_pow_add_succ_1 (W := E + 2) (by omega) b₁ (truncated_cubic_coefficient_le (by omega) (H + 2)))) _)
  refine ⟨(transform_generated_degree _ h_le_4921).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun y' U' B β e e' ψ p p' x' h_arg_1795 δ' N gp ex ⟨M', m', h_loc_14549⟩
    exists_ring_maps_with_nilpotent_images pp h_loc_7498 curve_point_vanishing_of_fiber_hypotheses ⟨g, g1, symmetric_shear_conjugation, j, transfer_invariant_valuation_predicate⟩ exists_transformed_matrix_data ⟨g', backward_orbit_level_compatibility, h_loc_15360, j', h_loc_20146⟩ ir hN => ?_⟩
  obtain ⟨R', q₂, b₂, pairing_mul_vec_eq_dot, graded_family_intertwining, -⟩ := polynomial_relation_of_integral y U t E x' h_arg_1795 δ' exists_transformed_matrix_data
  obtain ⟨sl, eL, eval_sum_smul_basis, ε, μ, w, q₃, b₃, mul_ad_eq_zero_of_weights⟩ := eq_zero_of_pairing_zero y U t B E q₁ e x 𝔱 δ R _ gp exists_ring_maps_with_nilpotent_images.fac.1 tr definable_coordinate_bounds
  obtain ⟨sl', -, -, _, _, _, _, -, h_arg_10071⟩ := eq_zero_of_pairing_zero y U t B E q₂ e x' h_arg_1795 δ' R' _ gp exists_ring_maps_with_nilpotent_images.fac.1 exists_transformed_matrix_data pairing_mul_vec_eq_dot
  obtain ⟨M, m, exi_145⟩ := gp.eventually_common_zero_condition.2
  obtain ⟨zero_free_polydisc_iff_ring_bifiltration, h_loc_8457, dependent_pair_germ_bound⟩ := psi y y' U U' β e e' ψ M M' gp.eventually_common_zero_condition.1.1 ex.1 exists_ring_maps_with_nilpotent_images exi_145 h_loc_14549
  obtain ⟨c0, symplectic_comparison_of_auxiliary_bounds, h_arg_4225⟩ := dependent_pair_germ_bound _ R sl
  obtain ⟨l, hl⟩ : ∃ l, l = [q₁, q₂, q₃, c₃ * M ^ 2, c₃ * M' ^ 2 * g, c₃ * M' ^ 2 * g', k, k', 5, p * p',
    (discr ↥(L ⊓ chain_of_injective_reindexing ⊔ F')).natAbs + (discr ↥(L ⊔ (L ⊓ chain_of_injective_reindexing ⊔ F'))).natAbs] := ⟨_, rfl⟩
  have valuation_specialization_of_integral_generator : ∀ D : IsHypersurfacePresentation, 0 < (2 * c).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs := fun D => mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2
    fun z => finite_scale_index.L.killing_det_ne_zero (R := ℚ) D.mem (by rw [← Adj_101.map_scaled_filtration (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]))
  have q0 : 0 < l.prod := List.prod_pos (by
    have := exi_145.1
    have := h_loc_14549.1
    simp only [hl, List.forall_mem_cons]
    exact ⟨definable_coordinate_bounds.pt.2.1, pairing_mul_vec_eq_dot.pt.2.1, mul_ad_eq_zero_of_weights.ww.2.2.2.1, by positivity, by positivity, by positivity, hk ▸ valuation_specialization_of_integral_generator D, hk' ▸ valuation_specialization_of_integral_generator D', by omega,
      mul_pos pp.pos h_loc_7498.pos, Nat.add_pos_left (Int.natAbs_pos.2 (discr_ne_zero _)) _, by simp⟩)
  have exists_monic_division_degree_bound : ∀ a ∈ l, a ∣ l.prod := fun a => List.dvd_prod
  generalize hq : l.prod = q at q0 exists_monic_division_degree_bound
  simp only [hl, List.forall_mem_cons] at exists_monic_division_degree_bound
  obtain ⟨v1, v2, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, v6, h_le_5573, h_loc_2371, h_loc_5733, v10, paired_coordinate_vector, -⟩ := exists_monic_division_degree_bound
  have extension_set_of_finset : Lie.complex_matrix_function_condition L := hL ▸ analytic_matrix_condition_sup (analytic_condition_adjoin_imaginary definable_coordinate_bounds.pt.2.2) ⟨f₀, t₀⟩
  have eK : matrix_defined_over_coordinates (L ⊓ chain_of_injective_reindexing) e := fun a b => ⟨residue_polynomial_1 (eL a b), congrFun₂ eval_sum_smul_basis a b⟩
  have iK : ∀ {a b : Type} (A : Matrix a b ℂ), (∀ σ : ℂ ≃+* ℂ, characters_agree_on_domain F₀ σ (.refl ℂ) → e.map σ = e → A.map σ = A) →
      matrix_defined_over_coordinates (L ⊓ (L ⊓ chain_of_injective_reindexing ⊔ F')) A := fun A h a b => (le_inf inf_le_left le_sup_left : L ⊓ chain_of_injective_reindexing ≤ L ⊓ (L ⊓ chain_of_injective_reindexing ⊔ F')) (mem_subfield_of_fixed_by_aut fun σ integral_projection_criterion => congrFun₂ (h σ (fun z o => integral_projection_criterion z
    ⟨(hL ▸ le_sup_right : F₀ ≤ L) o, (t₀ z o σ).2⟩) (ext fun a b => integral_projection_criterion _ (eK a b))) a b)
  have h_loc_10800 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ε * ε.map σ = ε := fun σ o => by
    obtain ⟨z, hz⟩ := mul_ad_eq_zero_of_weights.fa.2.2.2 _ (Adj_101.valuation_compatible_homogeneous σ mul_ad_eq_zero_of_weights.fa.2.2.1)
    have := congrArg (· * e) hz
    simp only [mul_assoc, smul_mul_assoc, show ε.map σ * e = e by rw [← o, ← Matrix.map_mul, mul_ad_eq_zero_of_weights.fa.2.1], mul_ad_eq_zero_of_weights.fa.2.1] at this
    rw [hz, ← smul_left_injective ℂ (fun z => mul_ad_eq_zero_of_weights.mu.2.2.2.1 (by rw [z, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
  have pi : ∀ (T : Submodule ℂ _) (R : EquivariantProjection D.L T) i, R.π i * R.π i = R.π i := fun T R i => Adj_101.matrix_ext_of_eval_eq fun y => by
    obtain ⟨s, o⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [← mulVec_mulVec, ← o, mulVec_smul, (R.proj_comp_smul_add i).2.1]
  refine ⟨q, hq ▸ (List.prod_le_pow_card l ((B + E + p + p' + 2) ^ a₂) ?_).trans_eq (by rw [hl, pow_mul]; rfl),
    ⟨⟨δ, δ', R, R', L, _, ε, μ, w, (3 + 4 * Complex.I) / 5, ⟨h_loc_14320, gp.eventually_common_zero_condition.1.1, exists_ring_maps_with_nilpotent_images, pp, h_loc_7498, curve_point_vanishing_of_fiber_hypotheses, v10, ir, hN⟩,
    ⟨⟨⟨definable_coordinate_bounds.pt.1, q0, extension_set_of_finset⟩, fun i => let ⟨a, b, c, d, e⟩ := definable_coordinate_bounds.pr i; ⟨a, matrix_integrality_of_dvd b v1, fun x y => residue_polynomial_1 (c x y), fun x => residue_polynomial_1 (d x), e⟩,
      fun c a m z => ⟨(definable_coordinate_bounds.transfer_invariant_valuation_predicate c a m z).1, fun j => residue_polynomial_1 ((definable_coordinate_bounds.transfer_invariant_valuation_predicate c a m z).2 j)⟩⟩, ⟨⟨pairing_mul_vec_eq_dot.pt.1, q0, pairing_mul_vec_eq_dot.pt.2.2⟩, fun i =>
      ⟨(pairing_mul_vec_eq_dot.pr i).1, matrix_integrality_of_dvd (pairing_mul_vec_eq_dot.pr i).2.1 v2, (pairing_mul_vec_eq_dot.pr i).2.2⟩, pairing_mul_vec_eq_dot.transfer_invariant_valuation_predicate⟩, (finrank_sup_le _ _).trans
        ((Nat.mul_le_mul real_linear_combination (hd ▸ (adjoin_bound_of_root graded_family_intertwining).2)).trans (by omega))⟩,
    ⟨⟨mul_ad_eq_zero_of_weights.fa, mul_ad_eq_zero_of_weights.mu, let ⟨a, b, c, _, e, f, g⟩ := mul_ad_eq_zero_of_weights.ww; ⟨a, b, c, q0, matrix_integrality_of_dvd e v3, matrix_integrality_of_dvd f v3, g⟩⟩, h_arg_10071.mu.2.2.2.2.2, zero_free_polydisc_iff_ring_bifiltration, sl, sl',
      matrix_integrality_of_dvd symplectic_comparison_of_auxiliary_bounds le_mul_pow_succ_of_div_le⟩, fun v o => ?_, ⟨⟨inferInstance, fun z m σ => ⟨map_mem_sup (L := L ⊓ chain_of_injective_reindexing) (σ := σ) (fun z m => ⟨(extension_set_of_finset.2.2 σ z m.1).1,
        (extension_set_of_finset.2.2 σ z m.1).2.symm.trans (congrArg σ m.2)⟩) (fun z m => (t' z m σ).1) z m,
      sup_le (c := chain_of_injective_reindexing) inf_le_right (fun z m => (t' z m σ).2) m⟩⟩, fun z m o => (le_sup_left : L ⊓ chain_of_injective_reindexing ≤ _) ⟨m, o⟩, iK e fun _ _ => id,
      iK ε fun σ _ o => ?_, iK ψ h_loc_8457, fun l v => ?_, h_loc_12618, padic_prime_ideal, Nat.le_of_dvd q0 paired_coordinate_vector⟩, ?_, by
        simp only [star_div₀, star_add, star_mul', star_ofNat, Complex.star_def, Complex.conj_I]
        linear_combination (-16 / 25) * Complex.I_mul_I, ?_, fun _ o _ => gaussian_unit_pow_ne_one o⟩⟩⟩
  · obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
    have polynomial_differentiation_condition_1 : 2 ≤ W := by omega
    have up : ∀ {x a}, x ≤ W ^ a → a ≤ a₂ → x ≤ W ^ a₂ := fun h o => h.trans (Nat.pow_le_pow_right (by omega) o)
    have successor_subspace : ∀ {x a}, x ≤ (E + 2) ^ a → x ≤ W ^ a := fun h => h.trans (Nat.pow_le_pow_left (by omega) _)
    have triple_sub_one_mul_eq_zero : ∀ {x y}, x ≤ W → y ≤ W → c₃ * x ^ 2 * y ≤ W ^ a₂ := fun h o => up (a := c₃ + 2 + 1) (by
      rw [pow_succ W, pow_add W]; exact Nat.mul_le_mul (Nat.mul_le_mul (truncated_cubic_coefficient_le polynomial_differentiation_condition_1 _) (Nat.pow_le_pow_left h 2)) o) (by omega)
    simp only [hl, List.forall_mem_cons, ← hW]
    exact ⟨up (successor_subspace b₁) (by omega), up (successor_subspace b₂) (by omega), up (b₃.trans (pow_le_span_bounded_monomials ((by omega : B + q₁ + 2 ≤ q₁ + W).trans
      (add_le_pow_add_succ_1 polynomial_differentiation_condition_1 (successor_subspace b₁) (pow_one W).ge)) _)) (by omega), mul_one (c₃ * _) ▸ triple_sub_one_mul_eq_zero (by omega) (by omega), triple_sub_one_mul_eq_zero (by omega) (by omega),
      triple_sub_one_mul_eq_zero (by omega) (by omega), up (truncated_cubic_coefficient_le polynomial_differentiation_condition_1 _) (by omega), up (truncated_cubic_coefficient_le polynomial_differentiation_condition_1 _) (by omega), up (truncated_cubic_coefficient_le polynomial_differentiation_condition_1 _) (by omega),
      up (a := 2) ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq W).symm) (by omega), up (add_le_pow_add_succ_1 polynomial_differentiation_condition_1 (successor_subspace (transform_generated_degree _ h_le_4921))
        (successor_subspace (transform_generated_degree _ (sup_le le_sup_left h_le_4921)))) (by omega), by simp⟩
  · have n1 : ∀ a : ℕ, v.ν a ≤ 1 := fun a => (pl 2).2.1 v _ (isIntegral_natCast a)
    replace o : v.ν p * v.ν p' = 1 := (map_mul _ _ _).symm.trans o
    exact ⟨⟨affine_relations_of_det_dvd pl v D q0 (by omega) (hk ▸ h_le_5573), affine_relations_of_det_dvd pl v D' q0 (by omega) (hk' ▸ h_loc_2371)⟩, ⟨zero_free_polydisc_iff_ring_bifiltration, sl, sl'⟩,
      separating_coordinates_map v pl q0 (.refl ℂ) (matrix_integrality_of_dvd symplectic_comparison_of_auxiliary_bounds le_mul_pow_succ_of_div_le), separating_coordinates_map v pl q0 (.refl ℂ) (matrix_integrality_of_dvd h_arg_4225 ((dvd_mul_right _ _).trans integer_height_one_prime)),
      fun i => separating_coordinates_map v pl q0 (.refl ℂ) (matrix_integrality_of_dvd (definable_coordinate_bounds.pr i).2.1 v1), fun i => separating_coordinates_map v pl q0 (.refl ℂ) (matrix_integrality_of_dvd (pairing_mul_vec_eq_dot.pr i).2.1 v2),
      fun i => g_of_lefschetz_and_symmetric_operators pl v q0 integer_height_one_prime ((n1 p).antisymm (o.ge.trans (mul_le_of_le_one_right (v.ν.nonneg _) (n1 p')))) zero_free_polydisc_iff_ring_bifiltration.2.1.1 zero_free_polydisc_iff_ring_bifiltration.2.2.2.1 h_arg_4225
        (transfer_invariant_valuation_predicate _ (definable_coordinate_bounds.pr i).1 (pi _ R i)), fun i => g_of_lefschetz_and_symmetric_operators pl v q0 v6 ((n1 p').antisymm (o.ge.trans (mul_le_of_le_one_left (v.ν.nonneg _)
          (n1 p)))) zero_free_polydisc_iff_ring_bifiltration.2.1.1 zero_free_polydisc_iff_ring_bifiltration.2.2.2.1 h_arg_4225 (h_loc_20146 _ (pairing_mul_vec_eq_dot.pr i).1 (pi _ R' i))⟩
  · have := congrArg (·.map σ) (h_loc_10800 σ.symm (ext fun a b => σ.symm_apply_eq.2 (congrFun₂ o a b).symm))
    simp only [Matrix.map_mul, Matrix.map_map, show ⇑σ ∘ ⇑σ.symm = id from funext σ.apply_symm_apply, Matrix.map_id] at this
    rw [← this, MatrixAction.denominator_elements_commute D.mem (Adj_101.valuation_compatible_homogeneous σ mul_ad_eq_zero_of_weights.fa.2.2.1) mul_ad_eq_zero_of_weights.fa.2.2.1, h_loc_10800 σ o]
  · obtain ⟨s, s1, s2⟩ := integral_coordinate_specialization L
    obtain ⟨s', s1', s2'⟩ := minpoly_eq_of_monic_irreducible l v
    classical
    refine ⟨(s ×ˢ s').image fun a => Classical.epsilon fun σ => characters_agree_on_domain L σ a.1 ∧ characters_agree_on_domain F' σ a.2, card_image_le.trans ((card_product _ _).trans_le
      ((Nat.mul_le_mul (s1.trans real_linear_combination) s1').trans (by omega))), fun σ bounded_polynomial_projection => ?_⟩
    obtain ⟨τ, m, a⟩ := s2 σ
    obtain ⟨τ', m', a'⟩ := s2' σ bounded_polynomial_projection
    have := Classical.epsilon_spec (p := fun σ => characters_agree_on_domain L σ τ ∧ characters_agree_on_domain F' σ τ') ⟨σ, a, a'⟩
    exact ⟨_, mem_image_of_mem _ (mk_mem_product m m'), characters_agree_on_sup (fun z o => (a z o.1).trans (this.1 z o.1).symm)
      fun z o => (a' z o).trans (this.2 z o).symm⟩
  · exact div_mem (add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) ((hL ▸ le_sup_right.trans le_sup_left : _ ≤ L)
      (mem_adjoin_simple_self _ _)))) (ofNat_mem _ _)
  · obtain ⟨z, rfl⟩ := h_loc_5733
    convert (isIntegral_natCast z).mul ((isIntegral_natCast 3).add ((isIntegral_natCast 4).mul is_integral_complex_i)) using 1
    push_cast; ring

end finite_scale_index.finitary_prime_condition.IntermediateRingOfIntegers
