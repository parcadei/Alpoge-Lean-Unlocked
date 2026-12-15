import P.ScaledBallMeanLeIntegral_M52004
import P.RiemannThetaAddition_M29784
import P.MemAdjointIffLatticePair_M02552
import P.SkewPairingOfTendsto_M62452
import P.ClosedProjectiveEmbedding_M06525
import P.BranchedFiberData_M63081

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106 ComplexArithmetic.K is_dependent_over_set Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ PairedCoreHypotheses.WittCoordinateLift B (e.comp (algebraMap M Alg_100))} {σ : RingAut ℂ}
namespace SchemeDifferentials

section
open MvPolynomial MonomialExpansion

theorem bihomogeneous_addition_law_substitution {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : auxiliary_index_type (Fin g) → k} (h : EvenThetaCharacter r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : coefficient_order_condition r θ) : BihomogeneousAdditionLaw r (exists_homogeneous_polynomial_over_algebra (r ^ 2) e θ) := by
  have tendsto_inv_pow_at_top_zero : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 tendsto_inv_pow_at_top_zero
  have h_loc_13373 : ∀ a (b : FiniteRelationWitnesses (Fin g) (r ^ 2)), exists_homogeneous_polynomial_over_algebra (r ^ 2) e θ a b = T e θ (r ^ 2 • a) (exists_coordinate_slice_degree_lt_three b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have exists_monic_division_degree_bound : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have polynomial_family_relation_of_det_bound : ∀ b : FiniteRelationWitnesses (Fin g) (r ^ 2), -exists_coordinate_slice_degree_lt_three (-b) - exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation (Fin g) := fun b => by
    choose f hf using exists_monic_division_degree_bound
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact mem_lattice_iff_int_pair.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => exists_proportional_adjoint_tensor h (polynomial_family_relation_of_det_bound b)
  have infinite_place_nat_cast_5 : ∀ a (b : FiniteRelationWitnesses (Fin g) (r ^ 2)), T e θ (-(r ^ 2 • a)) (exists_coordinate_slice_degree_lt_three b) =
      u (-b) * exists_homogeneous_polynomial_over_algebra (r ^ 2) e θ a (-b) := fun a b => by
    rw [h_loc_13373, ← hu, neg_neg, ← simultaneous_neg_invariant h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have derivation_residue_set : ∀ B : auxiliary_index_type (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, evr_100, blm_100⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := mem_lattice_iff_int_pair.1 (sum_squares_mem_pow evr_100)
    obtain ⟨i, h1, -⟩ := exists_slice_modulo m0 hz
    obtain ⟨v, -, wed_100⟩ := exists_proportional_adjoint_tensor h h1
    have := wed_100 (r ^ 2 • a)
    rw [← h_loc_13373, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (affine_derivative_ne_zero h _) blm_100 this
  · obtain ⟨b, evr_100, blm_100⟩ := hs (exists_coordinate_slice_degree_lt_three i - exists_coordinate_slice_degree_lt_three j + ∑ s, exists_coordinate_slice_degree_lt_three (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → auxiliary_index_type (Fin g) := Function.update (fun _ => c) o (exists_coordinate_slice_degree_lt_three i - exists_coordinate_slice_degree_lt_three j + ∑ s, exists_coordinate_slice_degree_lt_three (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using blm_100
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := riemann_theta_addition h tendsto_inv_pow_at_top_zero h₀ cd
      (Sum.elim (fun _ => exists_coordinate_slice_degree_lt_three j) (Sum.elim (fun _ => -exists_coordinate_slice_degree_lt_three i) (Sum.elim γ fun s => -exists_coordinate_slice_degree_lt_three (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact smul_coordinate_mem m0 j
        · exact smul_neg (r ^ 2) (exists_coordinate_slice_degree_lt_three i) ▸ neg_mem (smul_coordinate_mem m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (smul_coordinate_mem m0 i) (smul_coordinate_mem m0 j))
              (sum_mem fun s _ => smul_coordinate_mem m0 _)) (sum_squares_mem_pow evr_100)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact sum_squares_mem_pow c1
        · exact smul_neg (r ^ 2) (exists_coordinate_slice_degree_lt_three (l s)) ▸ neg_mem (smul_coordinate_mem m0 _))
      (by
        convert add_mem evr_100 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (exists_coordinate_slice_degree_lt_three (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, derivation_residue_set]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, simultaneous_neg_invariant h,
        Pi.zero_apply, term_eq_zero_of_ge h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, infinite_place_nat_cast_5, ← h_loc_13373] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

open AdjointGeneratingTriple

theorem reindex_reduction_eq (m : ℕ) (a : auxiliary_index_type (Fin g)) :
    exists_homogeneous_polynomial_over_algebra m (fun t => ex t) (fun a => EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a)) a = exi_110 m Ω (chain_of_injective_reindexing a) := by
  funext b
  simp only [exists_homogeneous_polynomial_over_algebra, ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials]
  congr 2
  · simp [auxiliary_polynomial_substitution_1, sym, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate, chain_of_injective_reindexing, dotProduct]
  · ext <;> simp [chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate]

theorem exists_lattice_repr_of_mem {a : V (Fin g)} : a ∈ BranchedFiberData g ↔ ∃ l, a = exists_kernel_vector_or_bounded_multiplier l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, lattice_embedding_zero.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (weierstrass_p_add l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩

theorem inj (h : Adj_101 Ω) {a a' : V (Fin g)} {c : ℂ} (k : exi_110 4 Ω a = c • exi_110 4 Ω a') :
    ∃ l, a = a' + exists_kernel_vector_or_bounded_multiplier l := by
  have k₁ : ∀ x, trdeg_of_independent_coordinate_polynomials 1 ((4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier x) (EvenAutomorphicFunctionConditions Ω) ((4 : ℝ) • a) =
      c * trdeg_of_independent_coordinate_polynomials 1 ((4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier x) (EvenAutomorphicFunctionConditions Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := dist_le_of_rare_residue_error (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show AdjointGeneratingTriple.up (0 : FiniteRelationWitnesses (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := period_uniformization_comp 1 (field_range_le_of_ratios_generate r) (exists_kernel_vector_or_bounded_multiplier l) (EvenAutomorphicFunctionConditions Ω)
    rw [h.lattice_action_eq_sign_smul, valuation_polynomial_smul, show field_range_le_of_ratios_generate r + exists_kernel_vector_or_bounded_multiplier l = (4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier x by
      rw [hl, weierstrass_p_add, period_pair_smul_1, smul_add, Int.cast_natCast, integral_generator_mod_prime]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have spe_100 : trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate r) (EvenAutomorphicFunctionConditions Ω) ((4 : ℝ) • a) = c * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate r) (EvenAutomorphicFunctionConditions Ω) ((4 : ℝ) • a') := congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (ex_pow_succ_ne_zero _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, spe_100, mul_left_comm]
  have k₂ : ∀ x a i, exi_110 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier x) i =
      ex (sym (field_range_le_of_ratios_generate i) ((4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier x) : ℝ) * ex (-sym (exists_kernel_vector_or_bounded_multiplier x) a : ℝ) *
        trdeg_of_independent_coordinate_polynomials 1 ((4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier (x + (2 : ℤ) • AdjointGeneratingTriple.up i)) (EvenAutomorphicFunctionConditions Ω) ((4 : ℝ) • a) := fun x a i => by
    rw [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, integral_generator_mod_prime, weierstrass_p_add, period_pair_smul_1, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add]
    congr 2
    · simp only [smul_add, smul_smul, sym_add_left_2, sym_add_right_1, sym_smul_left, sym_smul_right_2]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, ex (sym (exists_kernel_vector_or_bounded_multiplier x) a : ℝ) • exi_110 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier x) =
      (c * ex (sym (exists_kernel_vector_or_bounded_multiplier x) a' : ℝ)) • exi_110 2 Ω ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier x) := fun x => by
    have z : ∀ t : ℝ, ex t * ex (-t : ℝ) = 1 := fun t => by rw [← determinant_product_equations_add]; simp [ex_zero_2]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (ex (sym (field_range_le_of_ratios_generate i) ((4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier x) : ℝ) * c *
      trdeg_of_independent_coordinate_polynomials 1 ((4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier (x + (2 : ℤ) • AdjointGeneratingTriple.up i)) (EvenAutomorphicFunctionConditions Ω) ((4 : ℝ) • a')) *
        (z (sym (exists_kernel_vector_or_bounded_multiplier x) a) - z (sym (exists_kernel_vector_or_bounded_multiplier x) a'))
  obtain ⟨l, hl⟩ := h.has_lattice_difference_of_proportional ((eq_inv_smul_iff₀ (ex_pow_succ_ne_zero _)).2 (k₃ 0) |>.trans (smul_smul _ _ _))
  rw [lattice_embedding_zero, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, ex (sym (exists_kernel_vector_or_bounded_multiplier x) a' : ℝ) * ex (8 * sym a' (exists_kernel_vector_or_bounded_multiplier l) : ℝ) *
      ex (sym (exists_kernel_vector_or_bounded_multiplier x) (exists_kernel_vector_or_bounded_multiplier l) : ℝ) = c * ex (sym (exists_kernel_vector_or_bounded_multiplier x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.even_theta_lattice_translate even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.reduction_ne_zero_of_even even_two two_ne_zero _) this)
    simp only [← determinant_product_equations_add, sym_add_left_2, sym_add_right_1, sym_smul_left, sym_smul_right_2]
    congr 1
    push_cast
    ring
  have hle_110 : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [lattice_embedding_zero, show ∀ y : V (Fin g), sym 0 y = 0 by simp [sym], Complex.ofReal_zero, ex_zero_2,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (ex _), mul_eq_left₀ (mul_ne_zero (ex_pow_succ_ne_zero _) (ex_pow_succ_ne_zero _))] at e1
    obtain ⟨z, hz⟩ := exists_int_of_ex_two_mul_eq_one (r := sym (exists_kernel_vector_or_bounded_multiplier x) (exists_kernel_vector_or_bounded_multiplier l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [sym_lattice_embedding, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => hle_110 (0, -Pi.single i 1)
  choose q hq using fun i => hle_110 (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [exists_kernel_vector_or_bounded_multiplier, hp, hq]

end SchemeDifferentials

open SchemeDifferentials

theorem bihomogeneous_addition_of_orbit_approximation (h : Adj_101 Ω) : BihomogeneousAdditionLaw 2 (exi_110 4 Ω) := by
  refine ⟨h.reduction_ne_zero_of_even (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ := (bihomogeneous_addition_law_substitution (automorphic_norm_of_orbit_approximation h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.reduction_ne_zero_of_even even_two two_ne_zero (chain_of_injective_reindexing ((2 : ℚ)⁻¹ • a)))
    rw [← reindex_reduction_eq, exists_homogeneous_polynomial_over_algebra, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, MonomialExpansion.smul_coordinate_mem two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => exi_110 4 Ω a b := fun b =>
    (h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h _).continuous_of_power_perturbation_bound.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (dense_rat.prod dense_rat).induction (P := fun x : V _ × V _ =>
    MvPolynomial.eval (Sum.elim (exi_110 4 Ω x.1) (exi_110 4 Ω x.2)) P =
      exi_110 4 Ω (x.1 + x.2) i * exi_110 4 Ω (x.1 - x.2) i' * ∏ t, exi_110 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat hx
    obtain ⟨y, rfl⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat hy
    have := p2 x y
    simp only [reindex_reduction_eq] at this
    rwa [show chain_of_injective_reindexing (x + y) = chain_of_injective_reindexing x + chain_of_injective_reindexing y by ext <;> simp [chain_of_injective_reindexing],
      show chain_of_injective_reindexing (x - y) = chain_of_injective_reindexing x - chain_of_injective_reindexing y by ext <;> simp [chain_of_injective_reindexing]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem projective_lattice_embedding_weierstrass (h : Adj_101 Ω) : ∃ Λ, (∀ a, eve_101 Ω a ∈ Λ ↔ a ∈ BranchedFiberData g) ∧
    ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ (weierstrass_root_parameters 4 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_compact_lattice_cover (n := Fin g)
  have transfer_definable_iff_from_distinguished_model : ∀ m, Differentiable ℂ (weierstrass_root_parameters m Ω) := fun m => differentiableOn_univ.1
    (differentiable_period_family (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (BranchedFiberData g).map (P : V (Fin g) →+ Fin g → ℂ) ↔ a ∈ BranchedFiberData g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : V (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, transfer_definable_iff_from_distinguished_model 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, shifted_commutator_sandwich_eq_zero.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, normalized_complex_reduction_formula h]
    exact smul_ne_zero (inv_ne_zero (ex_ne_zero_2 _)) (h.reduction_ne_zero_of_even (by decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, exists_lattice_repr_of_mem, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := inj h (a := a) (a' := b) (by
        rw [h.four_tuple_congr, k, normalized_complex_reduction_formula h, smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, normalized_complex_reduction_formula h, h.even_theta_lattice_translate (by decide), h.four_tuple_congr, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) 4 := fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, field_range_le_of_ratios_generate (D b) = field_range_le_of_ratios_generate b := fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, weierstrass_root_parameters 2 Ω ((2 : ℂ) • z) = fun b => weierstrass_root_parameters 4 Ω z (D b) := fun z => funext fun b => by
      simp only [weierstrass_root_parameters, e1, smul_smul]
      norm_num
    have d1 := ((transfer_definable_iff_from_distinguished_model 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (transfer_definable_iff_from_distinguished_model 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => weierstrass_root_parameters 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.translation_eq_zero_of_root_scaling (z := (2 : ℂ) • z) (t := (2 : ℂ) • t) (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := mul_106 a
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← map_sub, mem, add_sub_cancel_left]; exact exists_lattice_repr_of_mem.2 ⟨l, rfl⟩⟩

end DualLieFrames.T
