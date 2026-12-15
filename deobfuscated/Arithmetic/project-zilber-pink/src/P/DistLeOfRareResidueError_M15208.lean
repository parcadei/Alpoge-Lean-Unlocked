import P.ZeroFreePolydiscIffRingBifiltration_M29731
import P.ValuationPowDegreeLeOfTotalDegreeLe_M26734

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LocalUnitEstimates
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p N : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {g g' u G' Γ : transform_compatible n A} {Z x : complex_coordinate_condition n A}
variable (H μ) in
def transfer_invariant_valuation_predicate (g : transform_compatible n A) : transform_compatible n A := of fun i j => if H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ then g i j else 0
variable (H μ) in
def GradedFractionGenerators (g : transform_compatible n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ → g i j = 0
theorem neg_bifiltration_iff_entries_vanish : RingBifiltration H (-μ) g ↔ ∀ i j, H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ → g i j = 0 := by simp only [RingBifiltration, dotProduct_neg, neg_lt_neg_iff]
theorem mul_mem_graded_fraction_generators (a : RingBifiltration H (-μ) g) (b : RingBifiltration H (-μ) g') : transfer_invariant_valuation_predicate H μ (g * g') = transfer_invariant_valuation_predicate H μ g * transfer_invariant_valuation_predicate H μ g' := by
  ext i j
  rw [neg_bifiltration_iff_entries_vanish] at a b
  simp only [transfer_invariant_valuation_predicate, of_apply, Matrix.mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy (H.wt m ⬝ᵥ μ) (H.wt i ⬝ᵥ μ) with c | c | c
    · simp [a i m c]
    · rw [if_pos c.symm, if_pos (c.trans h)]
    · simp [b m j (h ▸ c)]
  · exact (Finset.sum_eq_zero fun m _ => by
      split_ifs with c d
      exacts [absurd (c.trans d) h, mul_zero _, zero_mul _, zero_mul _]).symm
theorem GradedFractionGenerators.eq (a : GradedFractionGenerators H μ g) : transfer_invariant_valuation_predicate H μ g = g := Matrix.ext fun i j => by
  rw [transfer_invariant_valuation_predicate, of_apply]; split_ifs with h
  exacts [rfl, (a i j h).symm]
theorem GradedFractionGenerators.lo (a : GradedFractionGenerators H μ g) : RingBifiltration H (-μ) g := neg_bifiltration_iff_entries_vanish.2 fun i j h => a i j h.ne'
theorem transfer_invariant_predicate_comp : GradedFractionGenerators H μ (transfer_invariant_valuation_predicate H μ g) := fun _ _ h => if_neg h
theorem graded_fraction_generators_diagonal (d : Fin n → A) : GradedFractionGenerators H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h (e ▸ rfl)
theorem graded_image_of_monomial_bound : transfer_invariant_valuation_predicate H μ (g.map φ) = (transfer_invariant_valuation_predicate H μ g).map φ := Matrix.ext fun i j => by simp [transfer_invariant_valuation_predicate, apply_ite φ]
theorem mem_graded_generators_iff : GradedFractionGenerators H μ g ↔ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ := forall₂_congr fun i j =>
  not_imp_comm.trans (imp_congr_right fun _ => by
    rw [← sub_eq_zero, ← sub_dotProduct]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
theorem GradedFractionGenerators.bounded_bilinear_relation_complexity (a : GradedFractionGenerators H μ g) : Commute g (bounded_bilinear_relation_complexity p H μ A) := Matrix.ext fun i j => by
  rw [RankedValueSpace.bounded_bilinear_relation_complexity, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
  · rw [c]
  · rw [a i j c, mul_zero, mul_zero]
theorem pow_mul_vec_prime_smul {s : ℕ} (h : ∀ i, x i ≠ 0 → H.wt i ⬝ᵥ μ + s = 1) : (bounded_bilinear_relation_complexity p H μ A ^ N) *ᵥ x = (p : A) ^ (s * N) • x := funext fun i => by
  rw [bounded_bilinear_relation_complexity, diagonal_pow, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, pow_mul]
  by_cases c : x i = 0
  · rw [c, mul_zero, mul_zero]
  · rw [show (1 - H.wt i ⬝ᵥ μ).toNat = s by have := h i c; omega]
variable (E : BoundedLieFiltration.PairedRepresentationBounds H μ A)
include E
omit E in
theorem extension_apply_lower (z : wit_100 H μ ⊤ Z) : RingBifiltration H (-μ) (ex H Z) ∧ transfer_invariant_valuation_predicate H μ (ex H Z) = 1 := by
  have a := BoundedLieFiltration.PairedRepresentationBounds.lo z
  have b := a.mul (U := {s | s ⬝ᵥ μ = -2}) a fun s (c : _ = _) t (d : _ = _) => by rw [Set.mem_setOf, add_dotProduct, c, d]; rfl
  have q : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : transform_compatible n A) i j := fun i j h => by
    rw [ex, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, pow_two,
      not_not.1 (mt (a i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)),
      not_not.1 (mt (b i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)), smul_zero, add_zero, add_zero]
  refine ⟨neg_bifiltration_iff_entries_vanish.2 fun i j h => (q i j h.le).trans (one_apply_ne fun e => h.ne (e ▸ rfl)), Matrix.ext fun i j => ?_⟩
  rw [transfer_invariant_valuation_predicate, of_apply]; split_ifs with h
  exacts [q i j h.ge, (one_apply_ne fun e : i = j => h (e ▸ rfl)).symm]
variable (r : IsRegular (p : A))
include r
theorem admissible_pair_of_weight_nonpos (N : ℕ) : ∀ g, valuation_transform_condition H ⊤ g → RingBifiltration H (-μ) g → ∃ g', valuation_transform_condition H ⊤ g' ∧ bounded_bilinear_relation_complexity p H μ A ^ N * g = g' * bounded_bilinear_relation_complexity p H μ A ^ N := by
  induction N with
  | zero => exact fun g a _ => ⟨g, a, by simp⟩
  | succ N ih =>
    intro g a b
    have e := E.exi_106.directional_difference_product_bound (p := p) b
    obtain ⟨g', c, d⟩ := ih _ (E.exi_106.valuation_transform_of_commute r a e) (complex_eigenspace_factorization.2 (germ_bound_directional_difference (complex_eigenspace_factorization.1 b)))
    have f : bounded_bilinear_relation_complexity p H μ A * g = valuation_of_directional_difference p H (-μ) g * bounded_bilinear_relation_complexity p H μ A := smul_cancel_of_regular (r.pow 2) (by
      have h := E.opposite_weight_product_eq_prime_sq_smul (p := p)
      have h' := (graded_fraction_generators_diagonal _).bounded_bilinear_relation_complexity.eq.trans h
      rw [← mul_one (_ * g), ← mul_smul_comm, ← h', ← one_mul (valuation_of_directional_difference p H (-μ) g * _), ← smul_mul_assoc, ← h, mul_assoc, mul_assoc,
        ← mul_assoc g, ← mul_assoc (bounded_bilinear_relation_complexity p H (-μ) A), ← e]
      rfl)
    exact ⟨g', c, by rw [pow_succ, mul_assoc, f, ← mul_assoc, d, mul_assoc]⟩
theorem valuation_transform_scaled_power (a : valuation_transform_condition H ⊤ g) (b : RingBifiltration H (-μ) g) (N : ℕ) : ∃ k, valuation_transform_condition H ⊤ k ∧ twisted_matrix_product φ (bounded_bilinear_relation_complexity p H μ A * g) N = k * bounded_bilinear_relation_complexity p H μ A ^ N := by
  induction N with
  | zero => exact ⟨1, one_action_witt_lift, by simp [twisted_matrix_product]⟩
  | succ N ih =>
    obtain ⟨k, c, d⟩ := ih
    obtain ⟨g', e, f⟩ := admissible_pair_of_weight_nonpos E r (N + 1) g a b
    exact ⟨_, siegel_arithmetic_action_mul (map_aeval_matrix c φ) e, by
      rw [twisted_matrix_product, d, Matrix.map_mul, Matrix.map_pow, map_canonical_polynomial, mul_assoc, ← mul_assoc _ _ g, ← pow_succ, f, mul_assoc]⟩
theorem split (a : bounded_lattice_pairs_of_mem p H ⊤ N Γ) (b : RingBifiltration H (-μ) Γ) : bounded_lattice_pairs_of_mem p H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) N (transfer_invariant_valuation_predicate H μ Γ) ∧
    ∃ k, valuation_transform_condition H ⊤ k ∧ bounded_bilinear_relation_complexity p H μ A ^ N * Γ = k * (bounded_bilinear_relation_complexity p H μ A ^ N * transfer_invariant_valuation_predicate H μ Γ) := by
  have y := E.scaled_matrix_defect_mem r a b
  generalize hY : Γ *ᵥ E.h - (p : A) ^ N • E.h = Y at y
  have y' : wit_100 H μ ⊤ (-Y) := fun i h => y i (neg_ne_zero.1 h)
  have d : ∀ N, bounded_lattice_pairs_of_mem p H ⊤ N (bounded_bilinear_relation_complexity p H μ A ^ N) := fun N => by
    induction N with
    | zero => exact padic_subfield_at_zero one_action_witt_lift
    | succ N ih => exact pow_succ (bounded_bilinear_relation_complexity p H μ A) N ▸ valuation_eq_one_of_mul_eq_one ih (E.padic_subfield_of_differential_bound_1 ⟨1, one_action_witt_lift, (mul_one _).symm⟩)
  have dg : GradedFractionGenerators H μ (bounded_bilinear_relation_complexity p H μ A ^ N) := by rw [bounded_bilinear_relation_complexity, diagonal_pow]; exact graded_fraction_generators_diagonal _
  have t := (valuation_eq_one_of_mul_eq_one (padic_subfield_at_zero (p := p) (E.extension_condition_of_polynomial_subspace y')) (valuation_eq_one_of_mul_eq_one (d N) a)).1
  have t1 := t E.h
  rw [← mulVec_mulVec, ← mulVec_mulVec, eq_add_of_sub_eq hY, mulVec_add, mulVec_smul, pow_mul_vec_prime_smul (s := 2) fun i h => by rw [(y i h).1]; rfl,
    pow_mul_vec_prime_smul (s := 1) fun i h => by rw [show H.wt i = 0 from E.valuation_tuple_equiv_zero i h, zero_dotProduct]; rfl, smul_smul, ← pow_add, one_mul, two_mul,
    ← smul_add, mulVec_smul, mulVec_add, E.extension_apply_lower y' y, E.exp_mul_vec_eq_add y', add_comm E.h, add_neg_cancel_left, L.ad_smul_of_comm_ring, smul_mul_assoc,
    zero_add, E.adjoint_eq_canonical_transform] at t1
  have t2 : GradedFractionGenerators H μ (ex H (-Y) * (bounded_bilinear_relation_complexity p H μ A ^ N * Γ)) := fun i j h => by
    have := congrFun (congrFun (smul_cancel_of_regular (r.pow _) t1) i) j
    rw [canonical_transform, mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul, ← Int.cast_sub] at this
    refine (isUnit_of_dvd_unit ?_ E.log_height_ratio_le).mul_right_eq_zero.1 this
    have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
    have : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ ∣ 6 := by
      generalize hz : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = z
      obtain rfl | rfl | rfl | rfl : z = -2 ∨ z = -1 ∨ z = 1 ∨ z = 2 := by omega
      all_goals decide
    exact_mod_cast Int.cast_dvd_cast (α := A) _ _ this
  have matrix_submodule_bound_combined := t2.eq
  rw [mul_mem_graded_fraction_generators (extension_apply_lower y').1 (exists_leibniz_correction dg.lo b), mul_mem_graded_fraction_generators dg.lo b, (extension_apply_lower y').2, one_mul, dg.eq] at matrix_submodule_bound_combined
  obtain ⟨Γ', e⟩ := a.2.1
  have weierstrass_invariants_and_torsion_mem := isRegular_of_isLeftRegular_det (is_regular_det_of_prime_regular r a).left
  have s : GradedFractionGenerators H μ ((p : A) ^ (2 * N) • (1 : transform_compatible n A)) := by rw [smul_one_eq_diagonal]; exact graded_fraction_generators_diagonal _
  have b' : RingBifiltration H (-μ) Γ' := ring_bifiltration_of_mul_right b (is_regular_det_of_prime_regular r a) (by
    rw [show Γ' * Γ = (p : A) ^ (2 * N) • 1 from weierstrass_invariants_and_torsion_mem.left (by
      dsimp only; rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])]
    exact s.lo)
  refine ⟨⟨fun x => (isRegular_of_isLeftRegular_det (is_regular_det_of_prime_regular r (d N)).left).left (smul_cancel_of_regular (r.pow N) ?_),
    ⟨transfer_invariant_valuation_predicate H μ Γ', by rw [← mul_mem_graded_fraction_generators b b', e, s.eq]⟩, mem_graded_generators_iff.1 transfer_invariant_predicate_comp⟩, _, E.extension_condition_of_polynomial_subspace y, by
      rw [matrix_submodule_bound_combined, ← mul_assoc, mul_eq_one_comm.1 (E.ex_mul_ex_eq_one_of_add_eq_zero y), one_mul]⟩
  have := t x
  rw [← matrix_submodule_bound_combined, ← mulVec_mulVec, ← mul_assoc (ad _ _ _), ← (d N).1, zero_add, pow_add, mul_smul, mul_assoc, smul_mul_assoc, mul_assoc] at this
  dsimp only
  rw [mul_smul_comm, this]
omit r in
theorem dist_le_of_rare_residue_error (P : comm_ring_condition p A) (z : wit_100 H μ ⊤ Z) (hu : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u) (h : IsUnit (exists_open_root_multiplicity_bound H μ G'))
    (q : Pair p H μ ⊤ φ N (bounded_bilinear_relation_complexity p H μ A * ex H Z * u) G' Γ) : ∃ Γ₀ w k, bounded_lattice_pairs_of_mem p H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) N Γ₀ ∧ Γ₀.map φ * u = w * Γ₀ ∧
      valuation_transform_condition H ⊤ k ∧ coordinate_bounds_double_dim φ (bounded_bilinear_relation_complexity p H μ A * ex H Z * u) Γ N = k * (Γ₀ * bounded_bilinear_relation_complexity p H μ A ^ N) := by
  rw [mul_assoc] at q ⊢
  obtain ⟨k, g, shifted_commutator_sandwich_eq_zero, -, g1, g2, c⟩ := E.affine_relation_bifiltration_transfer P φ q.wn.2 h
  have u1 := mem_graded_generators_iff.2 hu.2
  have c1 := coeff_mul_sub_extremes_mem q.adjoint_commutator_estimate c
  have exi_122 := exists_leibniz_correction (extension_apply_lower z).1 u1.lo
  have b := E.eventually_plane_integral_estimate P g1 exi_122 g2 c1 (analytic_at_det_of_entries (siegel_arithmetic_action_mul (E.extension_condition_of_polynomial_subspace z) ⟨hu.1, fun _ _ _ => trivial⟩))
  obtain ⟨a, k', mul_106, e⟩ := split E P.1 (N := N) (by simpa using valuation_eq_one_of_mul_eq_one (padic_subfield_at_zero (p := p) shifted_commutator_sandwich_eq_zero) q.up) b
  obtain ⟨k'', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, e'⟩ := valuation_transform_scaled_power (φ := φ) E P.1 g1 g2 N
  have dg : GradedFractionGenerators H μ (bounded_bilinear_relation_complexity p H μ A) := graded_fraction_generators_diagonal _
  have c2 := congrArg (transfer_invariant_valuation_predicate H μ) c1
  rw [mul_mem_graded_fraction_generators (exists_leibniz_correction dg.lo g2) b, mul_mem_graded_fraction_generators dg.lo g2, mul_mem_graded_fraction_generators (induced_homology_map b φ) (exists_leibniz_correction dg.lo exi_122), mul_mem_graded_fraction_generators dg.lo exi_122, mul_mem_graded_fraction_generators (extension_apply_lower z).1 u1.lo,
    (extension_apply_lower z).2, one_mul, dg.eq, u1.eq, ← mul_assoc (transfer_invariant_valuation_predicate H μ _), transfer_invariant_predicate_comp.bounded_bilinear_relation_complexity.eq, graded_image_of_monomial_bound, mul_assoc, mul_assoc] at c2
  have scaled_product_le_scaled_sq := map_aeval_matrix shifted_commutator_sandwich_eq_zero (φ ^ N : A →+* A)
  refine ⟨_, _, _, a, (bilinear_left_cancel P.1 c2).symm, siegel_arithmetic_action_mul (eval_fixed_of_mem scaled_product_le_scaled_sq) (siegel_arithmetic_action_mul ad_mul_vec_eq_inclusion_mul_ad_mul_projection mul_106), ?_⟩
  rw [(transfer_invariant_predicate_comp.bounded_bilinear_relation_complexity.pow_right N).eq, mul_assoc, mul_assoc, ← e, ← mul_assoc k'', ← e', twisted_product_intertwines c1, Matrix.map_mul, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries scaled_product_le_scaled_sq), coordinate_bounds_double_dim]
end finite_scale_index.LocalUnitEstimates
