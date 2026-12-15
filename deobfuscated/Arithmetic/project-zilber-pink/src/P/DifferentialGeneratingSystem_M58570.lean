import P.ExistsBoundAfterMatrixMap_M37746
import P.BoundedLatticePairs_M44329
import P.CompatibleLevelOperators_M05993

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.growth_subalgebra
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.growth_subalgebra
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (SeparatedWeightBounds Mat_100 complex_vector_locus)
variable {n N l l₀ R t d e k : ℕ} {H : WeightedLieBasis N l} {H₀ : WeightedLieBasis n l₀} {x y : ℤ}

section
variable (σ : Std H)
include σ
theorem con_101 {i} (a : 0 ≤ H.wt i) (z : H.wt i ≠ 0) : ∃ k b s j, H.wt b = Pi.single k 1 ∧ H.L.c i b s ≠ 0 ∧ H.wt j + H.wt s = 0 ∧
    H.wt i = H.wt j + H.wt b ∧ 0 ≤ H.wt j := by
  obtain ⟨_, _, ν, cr⟩ := σ.lie_compatible_of_orthogonal_splitting z
  obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
    by_contra! f
    have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
    rw [cr.two] at this; omega
  have shifted_commutator_sandwich_eq_zero : 0 < ν k := pos_of_mul_pos_right hk (a k)
  have mul_106 : 0 < H.wt i k := pos_of_mul_pos_left hk shifted_commutator_sandwich_eq_zero.le
  obtain ⟨b, hb⟩ := σ.base.1 k
  obtain ⟨s, hs⟩ := binary_lie_comparison_property.exists_prime_le_of_derivative_det_not_mem cr (a := b) (by rw [hb]; simpa using shifted_commutator_sandwich_eq_zero)
  obtain ⟨j, e⟩ := binary_lie_comparison_property.adj_100 σ s
  have e2 : H.wt i = H.wt j + H.wt b := by rw [H.transfer_invariant_valuation_predicate _ _ _ hs, eq_neg_of_add_eq_zero_right e]; abel
  refine ⟨k, b, s, j, hb, hs, (add_comm _ _).trans e, e2, fun u => ?_⟩
  have := congrFun e2 u
  have := a u
  by_cases f : u = k <;> simp_all
theorem weight_induction_1 {p : ℕ → Fin N → Prop} (h0 : ∀ i, H.wt i = 0 → p 0 i) (h : ∀ (M : ℕ) i k b s j, H.wt b = Pi.single k 1 → H.L.c i b s ≠ 0 →
    H.wt j + H.wt s = 0 → H.wt i = H.wt j + H.wt b → H.wt i ⬝ᵥ 1 = M + 1 → p M j → p (M + 1) i) (M : ℕ) :
    ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 = M → p M i := by
  induction M with
  | zero => exact fun i a c => h0 i (by_contra fun z => (binary_lie_comparison_property.dot_one_pos_of_nonneg a z).ne' c)
  | succ M ih =>
    intro i a c
    obtain ⟨k, b, s, j, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := con_101 σ a fun z => by simp [z] at c; omega
    exact h M i k b s j p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul c (ih j closed_pair_orbit_bound (by rw [transpose_mul_form_eq_form_mul, add_dotProduct, p1] at c; simpa using c))
theorem pointed_extension_bound (i) : (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := by
  have p : ∀ i, 0 ≤ H.wt i → (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := fun i a => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    have := weight_induction_1 σ (p := fun M _ => Finset.range (M + 1) ⊆ Finset.univ.image fun j => (H.wt j ⬝ᵥ 1).natAbs)
      (fun i z => by simpa using ⟨i, by simp [z]⟩) (fun M i _ _ _ _ _ _ _ _ c ih => by
        rw [Finset.range_add_one]; exact Finset.insert_subset (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by omega⟩) ih) M i a c
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at this
    refine ⟨by omega, fun k => ?_⟩
    have q : H.wt i k * 1 ≤ H.wt i ⬝ᵥ 1 := Finset.single_le_sum (f := fun k => H.wt i k * 1) (fun k _ => by simpa using a k) (Finset.mem_univ k)
    have : 0 ≤ H.wt i k := a k
    omega
  refine (σ.base.2 i).elim (p i) fun a => ?_
  obtain ⟨j, e⟩ := binary_lie_comparison_property.adj_100 σ i
  simpa [eq_neg_of_add_eq_zero_right e] using p j (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 a)
theorem height_singleton_le {i} (c : H.wt i ⬝ᵥ 1 = 1) : ∃ k, H.wt i = Pi.single k 1 := by
  have a := (σ.base.2 i).resolve_right fun a => (c ▸ one_pos : 0 < H.wt i ⬝ᵥ 1).not_ge (Finset.sum_nonpos fun k _ => by simpa using a k)
  obtain ⟨k, b, s, j, p1, -, -, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := con_101 σ a fun z => by simp [z] at c
  rw [transpose_mul_form_eq_form_mul, add_dotProduct, p1] at c
  exact ⟨k, by rw [transpose_mul_form_eq_form_mul, p1, show H.wt j = 0 from by_contra fun z => (binary_lie_comparison_property.dot_one_pos_of_nonneg closed_pair_orbit_bound z).ne' (by simpa using c), zero_add]⟩
theorem index_le_size : l ≤ N := σ.rank ▸ (Finset.card_filter_le _ _).trans (by simp)
theorem Sc.wt (s : Sc R H.L) (i k) : SeparatingRingProjections R 1 (H.wt i k) := by have := (pointed_extension_bound σ i).2 k; have := s.1; rw [SeparatingRingProjections, pow_one]; omega
end
section
variable (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem valuation_det_le_mul_prod : (scaled_mul_mem_filtration H.L ℤ).det.natAbs + 3 ≤ CompatibleLevelOperators R 3 := by
  have := (separating_projections_det h s.1 s.scaled_mul_mem_filtration).exists_ring_maps_with_nilpotent_images (k := 2) h (by nlinarith)
  have : 99 * CompatibleLevelOperators R 2 ≤ CompatibleLevelOperators R 3 := refinement_mul h
  have := term_le_fibre_bound (k := 2) h
  omega
omit σ in
theorem nat_abs_le_level_bound {i j m ν} (c : InvariantPolynomialCorrespondence H i j m ν) : m.natAbs ≤ CompatibleLevelOperators R 3 := c.multiplicity_eq_commutator_entry ▸ (s.exists_integral_commutator_expansion h _ _ _ _).exists_ring_maps_with_nilpotent_images h ((by omega : 4 ≤ R).trans (Nat.le_self_pow (by omega) R))
theorem separated_weights_of_factorial_unit_1 {c : ℕ} (e : CompatibleLevelOperators R 3 ≤ c) (A : Type) [CommRing A] (u : IsUnit (c.factorial : A)) : SeparatedWeightHypotheses H A ∧ SeparatedWeightBounds H A ∧ ConvexEquivariantParametrization H A := by
  have γ := σ.g_of_lefschetz_and_symmetric_operators ((valuation_det_le_mul_prod σ s h).trans e) u
  have ln := (index_le_size σ).trans s.1
  have k : ∀ {d z}, SeparatingRingProjections R d z → d ≤ R ^ 2 → z ≠ 0 → IsUnit (z : A) := fun a b z => abs_val_eq_one_of_valuation_eq_one u z ((a.exists_ring_maps_with_nilpotent_images h b).trans ((norm_word_sum_le h (by omega)).trans e))
  obtain ⟨μ, hμ⟩ := adjoint_mul_vec_eq_zero h ln 2
  refine ⟨⟨γ, σ, fun d => abs_val_eq_one_of_valuation_eq_one u d.ne ((nat_abs_le_level_bound s h d).trans e), μ, fun a b f => ?_⟩, ⟨γ, σ, fun i j a b => ?_,
    fun a b j => k ((s.wt σ a j).fg_adjoin_and_is_transcendence_basis h (s.wt σ b j)) (by nlinarith), fun i a b => k (s.c i a b) (by nlinarith)⟩, fun f a b j =>
      k (((s.wt σ a j).le h).fg_adjoin_and_is_transcendence_basis h (separating_sum (by simpa using ln) fun i => (s.wt σ b i).mul (s.wt σ (f i) j))) (by nlinarith)⟩
  · obtain ⟨p, q⟩ := hμ (H.wt a - H.wt b) fun j => (s.wt σ a j).fg_adjoin_and_is_transcendence_basis h (s.wt σ b j)
    rw [← sub_dotProduct]
    exact k q (by nlinarith) (mt p (sub_ne_zero.2 f))
  · obtain ⟨m, ν, d⟩ := σ.homogeneous_triple_comparison a b
    exact ⟨m, ν, d, abs_val_eq_one_of_valuation_eq_one u d.ne ((nat_abs_le_level_bound s h d).trans e)⟩
end

variable (H H₀) in
structure NormalizedWeightCoordinates (r : Fin N → Fin n) {K : Type} [Field K] (Q : Matrix (Fin N) (Fin n) K) : Prop where
  g_of_lefschetz_and_symmetric_operators : SeparatedWeightBounds H K
  hm : ∀ x, Q * ad H₀.L K x = ad H.L K (Q *ᵥ x) * Q
  definable_coordinate_bounds : ∀ i, H.wt i ≠ 0 → H₀.wt (r i) ≠ 0 ∧ Q i (r i) ≠ 0 ∧ (∀ a, a ≠ i → Q a (r i) = 0) ∧ ∀ j, j ≠ r i → Q i j = 0
  homogeneous_pullback_vanishing : ∀ a j, H.wt a = 0 → H₀.wt j ≠ 0 → Q a j = 0
  isi_100 : ∀ i k, H.wt i = Pi.single k 1 → Q i (r i) = 1
section
variable {r : Fin N → Fin n} {K : Type} [Field K] {Q : Matrix (Fin N) (Fin n) K} (q : NormalizedWeightCoordinates H H₀ r Q) {i j : Fin N}
include q
theorem NormalizedWeightCoordinates.exists_uniform_residue_bound {A : transform_compatible n K} {B : transform_compatible N K} (e : Q * A = B * Q) (a : H.wt i ≠ 0) (b : H.wt j ≠ 0) : Q i (r i) * A (r i) (r j) = B i j * Q j (r j) := by
  have := congrFun₂ e i (r j)
  rwa [mul_apply, mul_apply, Finset.sum_eq_single_of_mem (r i) (Finset.mem_univ _) fun c _ f => by rw [(q.definable_coordinate_bounds i a).2.2.2 c f, zero_mul],
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun c _ f => by rw [(q.definable_coordinate_bounds j b).2.2.1 c f, mul_zero]] at this
theorem NormalizedWeightCoordinates.E (a : H.wt i ≠ 0) : Q * (H₀.L.c (r i)).map (Int.cast : ℤ → K) = Q i (r i) • (H.L.c i).map (Int.cast : ℤ → K) * Q := by
  rw [← coeff_derivative_recurrence, ← coeff_derivative_recurrence, q.hm, ← ad_smul_of_comm_ring]
  exact congrArg (ad H.L K · * Q) (funext fun c => by by_cases f : c = i <;> simp [f, (q.definable_coordinate_bounds i a).2.2.1 c])
theorem NormalizedWeightCoordinates.frobenius_descent_of_stable (a : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) : K) ≠ 0 ∧
    ((H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)) (r i) (r i) : ℤ) =
      Q i (r i) * Q j (r j) * ((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) := by
  obtain ⟨m, ν, c, u⟩ := q.g_of_lefschetz_and_symmetric_operators.homogeneous_triple_comparison i j a e
  have := q.exists_uniform_residue_bound (A := (Int.castRingHom K).mapMatrix (H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)))
    (B := (Q i (r i) * Q j (r j)) • (Int.castRingHom K).mapMatrix (H.L.c i * H.L.c j - H.L.c j * H.L.c i)) (by
      simp only [map_sub, map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.mul_sub, ← Matrix.mul_assoc, q.E a, q.E c.coroot_bracket_basis]
      simp only [Matrix.mul_assoc, q.E a, q.E c.coroot_bracket_basis, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul]
      module) a a
  exact ⟨c.multiplicity_eq_commutator_entry ▸ u.ne_zero, mul_left_cancel₀ (q.definable_coordinate_bounds i a).2.1 (this.trans (mul_comm _ _))⟩
end
variable (H H₀) in
def DifferentialGeneratingSystem (r : Fin N → Fin n) (t d : ℕ) (a : Fin N) (j : Fin n) : Prop := ∃ u v : ℤ, SeparatingRingProjections t d u ∧ SeparatingRingProjections t d v ∧
  ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), NormalizedWeightCoordinates H H₀ r Q → (v : K) ≠ 0 ∧ v * Q a j = u
theorem exists_valuation_extension_adjoin (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) (a j) : DifferentialGeneratingSystem H H₀ r R (R ^ 2) a j := by
  have z : ∀ {d a j}, (∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), NormalizedWeightCoordinates H H₀ r Q → Q a j = 0) → DifferentialGeneratingSystem H H₀ r R d a j := fun f =>
    ⟨0, 1, separating_projections_zero, separating_projections_of_large_parameter h, fun K _ Q q => by simp [f K Q q]⟩
  have p : ∀ i, 0 ≤ H.wt i → H.wt i ≠ 0 → DifferentialGeneratingSystem H H₀ r R (5 * R) i (r i) := fun i a b => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    obtain ⟨u, v, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := weight_induction_1 σ (p := fun M i => H.wt i ≠ 0 → DifferentialGeneratingSystem H H₀ r R (5 * M) i (r i)) (fun i z f => (f z).elim)
      (fun M i k b s' j p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul _ ih i0 => by
        by_cases eventually_eq_of_equal_invariants : H.wt j = 0
        · exact ⟨1, 1, separating_projections_of_large_parameter h, separating_projections_of_large_parameter h, fun K _ Q q => by simp [q.isi_100 i k (by rw [transpose_mul_form_eq_form_mul, eventually_eq_of_equal_invariants, zero_add, p1])]⟩
        obtain ⟨u, v, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := ih eventually_eq_of_equal_invariants
        refine ⟨_, _, (f1.mul (s.exists_integral_commutator_expansion h j s' j j)).mul (s₀.c (r i) (r b) (r s')), (f2.mul (s₀.exists_integral_commutator_expansion h (r j) (r s') (r j) (r j))).mul (s.c i b s'),
          fun K _ Q q => ?_⟩
        obtain ⟨g1, g2⟩ := map_ring_bifiltration_exp_mul_exp K Q q
        obtain ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := q.frobenius_descent_of_stable eventually_eq_of_equal_invariants projection_eq_of_bracket_eq_zero
        have polynomial_bound_of_joint_filtration := q.exists_uniform_residue_bound (q.E i0) (i := b) (by simp [p1]) (binary_lie_comparison_property.opposite_weight_ne_zero projection_eq_of_bracket_eq_zero eventually_eq_of_equal_invariants)
        rw [q.isi_100 b k p1, Matrix.smul_apply, map_apply, map_apply, smul_eq_mul, one_mul] at polynomial_bound_of_joint_filtration
        simp only [Int.cast_mul, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, ← g2]
        exact ⟨mul_ne_zero (mul_ne_zero g1 (mul_ne_zero (mul_ne_zero (q.definable_coordinate_bounds j eventually_eq_of_equal_invariants).2.1 (q.definable_coordinate_bounds _ (binary_lie_comparison_property.opposite_weight_ne_zero projection_eq_of_bracket_eq_zero eventually_eq_of_equal_invariants)).2.1) lift_compatibility_of_intertwining))
          (q.g_of_lefschetz_and_symmetric_operators.str _ _ _ p2).ne_zero, by ring⟩) M i a c b
    have := (pointed_extension_bound σ i).1
    have := s.1
    exact ⟨u, v, f1.le h, f2.le h, map_ring_bifiltration_exp_mul_exp⟩
  have has_prescribed_valuation_weights_1 : 5 * R + 4 ≤ R ^ 2 := by nlinarith
  by_cases a0 : H.wt a = 0
  · by_cases eventually_eq_of_equal_invariants : H₀.wt j = 0
    swap
    · exact z fun K _ Q q => q.homogeneous_pullback_vanishing a j a0 eventually_eq_of_equal_invariants
    refine ⟨cramer (scaled_mul_mem_filtration H.L ℤ) (fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) a, (scaled_mul_mem_filtration H.L ℤ).det,
      (separating_projections_det (d := 4) h s.1 fun b c => ?_).le h, (separating_projections_det h s.1 s.scaled_mul_mem_filtration).le h, fun K _ Q q => ⟨determinant_eq_int_cast (H := H) (R := K) ▸ q.g_of_lefschetz_and_symmetric_operators.scaled_mul_mem_filtration.ne_zero, ?_⟩⟩
    · rw [updateCol_apply]
      split_ifs
      exacts [(separating_sum (by simpa using s.1) fun i => (s.c b i i).mul (e := 1) (by split_ifs; exacts [separating_projections_zero, s₀.c _ _ _])).le h, s.scaled_mul_mem_filtration b c]
    have c : Q *ᵥ Pi.single j 1 ∈ integer_relation_submodule H K {0} := fun i f => by simpa using (q.definable_coordinate_bounds i f).2.2.2 j fun g => (q.definable_coordinate_bounds i f).1 (g ▸ eventually_eq_of_equal_invariants)
    obtain ⟨t, e⟩ := σ.exists_ad_parameter c
    have e2 : ∀ i, (((if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i) : ℤ)) : K) = coefficient_bound_of_algebraic_independence H t i i := fun i => by
      split_ifs with f
      · simp [coefficient_bound_of_algebraic_independence, f]
      · have := q.exists_uniform_residue_bound (q.hm (Pi.single j 1)) f f
        rw [coeff_derivative_recurrence, e, mul_comm] at this
        exact mul_right_cancel₀ (q.definable_coordinate_bounds i f).2.1 this
    have spe_100 := congrArg ((Int.castRingHom K) ∘ ·) (mulVec_cramer (scaled_mul_mem_filtration H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i))
    have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 q.g_of_lefschetz_and_symmetric_operators.scaled_mul_mem_filtration) (a₁ := ((scaled_mul_mem_filtration H.L ℤ).det : K) • Q *ᵥ Pi.single j 1)
      (a₂ := (Int.castRingHom K) ∘ cramer (scaled_mul_mem_filtration H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) (funext fun b => by
        rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct b (scaled_mul_mem_filtration H.L K *ᵥ Q *ᵥ _), dot_killing_mul_vec_eq_trace_2, e, coeff_derivative_recurrence]
        refine Eq.trans ?_ ((congrFun spe_100 b).symm.trans ((Int.castRingHom K).map_mulVec _ _ b))
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, eq_intCast, e2]
        simp [coefficient_bound_of_algebraic_independence, trace])
    simpa using congrFun this a
  by_cases f : j = r a
  swap
  · exact z fun K _ Q q => (q.definable_coordinate_bounds a a0).2.2.2 j f
  subst f
  rcases σ.base.2 a with b | b
  · exact let ⟨u, v, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := p a b a0; ⟨u, v, f1.le h, f2.le h, map_ring_bifiltration_exp_mul_exp⟩
  obtain ⟨i, e⟩ := binary_lie_comparison_property.adj_100 σ a
  have i0 := binary_lie_comparison_property.opposite_weight_ne_zero e a0
  obtain ⟨u, v, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := p i (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 b) i0
  refine ⟨_, _, (f2.mul (s₀.exists_integral_commutator_expansion h (r a) (r i) (r a) (r a))).le h, (f1.mul (s.exists_integral_commutator_expansion h a i a a)).le h, fun K _ Q q => ?_⟩
  obtain ⟨g1, g2⟩ := map_ring_bifiltration_exp_mul_exp K Q q
  obtain ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := q.frobenius_descent_of_stable a0 e
  simp only [Int.cast_mul, level_subgroup_of_matrix_and_polynomial, ← g2]
  exact ⟨mul_ne_zero (mul_ne_zero g1 (q.definable_coordinate_bounds i i0).2.1) lift_compatibility_of_intertwining, by ring⟩
theorem den (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) : ∃ (D : ℤ) (δ : Matrix (Fin N) (Fin n) ℤ),
    SeparatingRingProjections R (R ^ 5) D ∧ (∀ a j, SeparatingRingProjections R (R ^ 5) (δ a j)) ∧ ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), NormalizedWeightCoordinates H H₀ r Q →
      (D : K) ≠ 0 ∧ δ.map (Int.cast : ℤ → K) = (D : K) • Q := by
  choose u v f1 f2 map_ring_bifiltration_exp_mul_exp using fun p : Fin N × Fin n => exists_valuation_extension_adjoin σ s s₀ h r p.1 p.2
  have c : ∀ T : Finset (Fin N × Fin n), R ^ 2 + R ^ 2 * T.card ≤ R ^ 5 := fun T => by
    have a : T.card ≤ R * R := T.card_le_univ.trans (by simpa using Nat.mul_le_mul s.1 s₀.1)
    rw [← mul_one_add, pow_add R 2 3]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul h h])
  refine ⟨∏ p, v p, of fun a j => u (a, j) * ∏ p ∈ Finset.univ.erase (a, j), v p, (separating_prod f2).le h (le_of_add_le_right (c _)),
    fun a j => ((f1 _).mul (separating_prod f2)).le h (c _), fun K _ Q q =>
      ⟨by rw [Int.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun p _ => (map_ring_bifiltration_exp_mul_exp p K Q q).1, Matrix.ext fun a j => ?_⟩⟩
  rw [map_apply, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (a, j)), Int.cast_mul, Int.cast_mul, ← (map_ring_bifiltration_exp_mul_exp (a, j) K Q q).2]
  exact mul_right_comm _ _ _
section
variable {K : Type} [Field K] {w : complex_vector_locus l} {g g' : transform_compatible N K} (σ : Std H) (ht : ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1) (s : Com_101 H w g g')
include σ ht s
theorem generic_fiberwise_relations_symm : Com_101 H w.symm g' g := ⟨mul_eq_one_comm.1 s.inv, s.hm.exi_104 s.inv, s.mon.exi_104 s.inv, fun a b k p q => by
  have e : H.wt b = w (H.wt a) := by rw [q, w.apply_symm_apply]
  obtain ⟨k', f⟩ := height_singleton_le σ (i := a) (by rw [← ht, ← e, p]; simp)
  have := congrFun₂ (show g' * g = 1 from mul_eq_one_comm.1 s.inv) a a
  rwa [mul_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun c _ u => by rw [s.mon.homogeneous_gradient_estimate (by simp [f]) e c u, mul_zero],
    s.isi_100 b a k' f e, mul_one, one_apply_eq] at this⟩
theorem normalized_coordinates_of_weight_reindex (δ : SeparatedWeightBounds H K) {r} (e : ∀ a, H.wt a = w (H.wt (r a))) : NormalizedWeightCoordinates H H r g := ⟨δ, s.hm, fun i a =>
    have z : H.wt (r i) ≠ 0 := fun z => a (by rw [e, z, map_zero])
    ⟨z, let ⟨b, f⟩ := binary_lie_comparison_property.exists_ne_zero_in_column s.inv (r i); not_not.1 (mt (s.mon.homogeneous_gradient_estimate z (e i) b) f) ▸ f, s.mon.homogeneous_gradient_estimate z (e i), fun j f => s.mon i j fun u =>
      f (H.one _ _ (w.injective ((e i).symm.trans u)) z).symm⟩,
  fun a j p q => s.mon a j fun u => q (w.map_eq_zero_iff.1 (u.symm.trans p)), fun i k p =>
    let ⟨k', f⟩ := height_singleton_le σ (i := r i) (by rw [← ht, ← e, p]; simp); s.isi_100 i _ k' f (e i)⟩
end
theorem exists_generic_fiber_relations (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : complex_vector_locus l} (d : complex_weight_condition_1 H w) (c : ℕ) (e : CompatibleLevelOperators R 6 ≤ c) : ∃ δ δ' : transform_compatible N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : transform_compatible N k, Com_101 H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → Com_101 H w (scaled_from_cols_weight_le r δ) (scaled_from_cols_weight_le r δ') := by
  choose r hr using d.2.1
  choose r' hr' using d.1
  obtain ⟨D, δ, a1, a2, a3⟩ := den σ s s h r
  obtain ⟨D', δ', evr_100, blm_100, def_100⟩ := den σ s s h r'
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (separated_weights_of_factorial_unit_1 σ s h ((norm_word_sum_le h (by omega)).trans e) k u).2.1
  obtain ⟨c1, c2⟩ := a3 k g (normalized_coordinates_of_weight_reindex σ d.2.2 q γ fun a => by rw [hr, w.apply_symm_apply])
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := def_100 k g' (normalized_coordinates_of_weight_reindex σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (generic_fiberwise_relations_symm σ d.2.2 q) γ fun a => by
    rw [hr', w.symm_apply_apply])
  have indexed_polynomial_parameter_condition : 2 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, SeparatingRingProjections R (2 * R ^ 5 + 8) x → SeparatingRingProjections R (2 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (abs_val_eq_one_of_valuation_eq_one u o (((a.fg_adjoin_and_is_transcendence_basis h b).exists_ring_maps_with_nilpotent_images h indexed_polynomial_parameter_condition).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, SeparatingRingProjections R (R ^ 5) D → (D : k) ≠ 0 → ∀ δ : transform_compatible N ℤ, ∃ y : A, y * D = 1 ∧ scaled_from_cols_weight_le x (((c.factorial : ℤ) / D) • δ) = scaled_from_cols_weight_le y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.exists_ring_maps_with_nilpotent_images h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [scaled_from_cols_weight_le, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := i D a1 c1 δ
  obtain ⟨y', h_le_4472, distinguished_value_2⟩ := i D' evr_100 curve_point_vanishing_of_fiber_hypotheses δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ integer_ring_criterion_of_saturation
  rw [y2, distinguished_value_2]
  refine ⟨Matrix.ext fun a b => ?_, bounded_ratio_multiplier_of_joint_hypotheses fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((separating_projections_mul s.1 a2 blm_100 a b).le h) (((a1.mul evr_100).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [separating_projections_of_large_parameter h, separating_projections_zero])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [scaled_from_cols_weight_le, scaled_from_cols_weight_le, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, mixed_anticommutator_eq_scaled_delta, h_le_4472, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (separating_projections_mul s.1 a2 (s.c j) a b)).le h) ((separating_projections_mul (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => separating_sum (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [coeff_derivative_recurrence] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [coeff_derivative_recurrence]
    simp only [scaled_from_cols_weight_le, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, mixed_anticommutator_eq_scaled_delta, one_mul]
  · simp [scaled_from_cols_weight_le, z ((a2 a b).le h) separating_projections_zero (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [scaled_from_cols_weight_le, z ((a2 a b).le h) (a1.le h) (by rw [en, q.isi_100 a b j p f, mul_one])] using mixed_anticommutator_eq_scaled_delta
theorem adic_lifting_of_orthogonality {M ι : Type} [Monoid M] [Fintype ι] {S : Set M} (f : M → ι) (i : Set.InjOn f (Submonoid.closure S)) {x}
    (m : x ∈ Submonoid.closure S) : ∃ L : List M, L.length ≤ Fintype.card ι ∧ (∀ y ∈ L, y ∈ S) ∧ L.prod = x := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure m
  induction e : L.length using Nat.strong_induction_on generalizing L with | _ n ih =>
  subst e
  by_cases! c : L.length ≤ Fintype.card ι
  · exact ⟨L, c, a, rfl⟩
  have t : ∀ j, (L.take j).prod ∈ Submonoid.closure S := fun j => list_prod_mem fun y u => Submonoid.subset_closure (a y (List.mem_of_mem_take u))
  obtain ⟨p, q, lt, e⟩ : ∃ p q : Fin L.length, p < q ∧ f (L.take p).prod = f (L.take q).prod := by
    obtain ⟨p, q, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin L.length => f (L.take j).prod) (by simpa using c)
    exact ne.lt_or_gt.elim (fun u => ⟨p, q, u, e⟩) fun u => ⟨q, p, u, e.symm⟩
  have e' : (L.take p ++ L.drop q).prod = L.prod := by rw [List.prod_append, i (t p) (t q) e, List.prod_take_mul_prod_drop]
  exact e' ▸ ih _ (by have := q.2; have : p.1 < q.1 := lt; simp; omega) _
    (fun y u => a y ((List.mem_append.1 u).elim List.mem_of_mem_take List.mem_of_mem_drop)) (e'.symm ▸ m) rfl
open binary_lie_comparison_property in
theorem bounded_lattice_pairs (σ : Std H) (Λ : IntegralLieBracketBasis l) (A : Type) [CommRing A] (B : Subring A) (γ : SeparatedWeightBounds H B) : ∀ g ∈ iterated_twisted_derivation H Λ B,
    BoundedLatticePairs H B (entry_condition H B {i | H.wt i ∈ Λ}) (3 * (N + 1) ^ N) g := fun g ⟨a, w, b, ω, c, d⟩ => by
  classical
  obtain ⟨L, l1, exists_square_decomposition_of_quartic, rfl⟩ := adic_lifting_of_orthogonality (ι := Fin N → Option (Fin N)) (fun ω j => if u : ω (H.wt j) ∈ Set.range H.wt then some u.choose else none)
    (fun ω p ω' q e => LinearMap.pi_ext fun k z => by
      obtain ⟨j, f⟩ := σ.base.1 k
      have p' := (σ.weight_range_and_lattice_congruence p).1 _ ⟨j, rfl⟩
      have q' := (σ.weight_range_and_lattice_congruence q).1 _ ⟨j, rfl⟩
      have := congrFun e j
      simp only [dif_pos p', dif_pos q', Option.some.injEq] at this
      rw [← mul_one z, ← smul_eq_mul, Pi.single_smul, map_smul, map_smul, ← f, ← p'.choose_spec, ← q'.choose_spec, this]) c
  have k : ∀ L : List (period_endomorphism_algebra l), (∀ y ∈ L, y ∈ configuration_set H (· ∈ Λ)) → ∃ (g : transform_compatible N A) (w : complex_vector_locus l), Mat_100 H w g ∧ (∀ v, w v = L.prod v) ∧
      BoundedLatticePairs H B (entry_condition H B {i | H.wt i ∈ Λ}) (3 * L.length) g := fun L u => by
    induction L with
    | nil => exact ⟨1, _, rational_adjoint_span_of_mem (one_mem (T H B)), fun _ => rfl, .tor (one_mem _)⟩
    | cons y L ih =>
      obtain ⟨g', w', evr_100, blm_100, def_100⟩ := ih fun y v => u y (List.mem_cons_of_mem _ v)
      obtain ⟨i, j, m, ν, c, h, rfl⟩ := u y List.mem_cons_self
      obtain ⟨m', _, c', u⟩ := γ.homogeneous_triple_comparison i j c.specialize_at_vanishing_parameter c.adj_100
      obtain ⟨b, p, q⟩ := γ.rational_adjoint_span_of_root_product c (by rwa [c.multiplicity_eq_commutator_entry, ← c'.multiplicity_eq_commutator_entry])
      have r : entry_condition H B {i | H.wt i ∈ Λ} i 1 := ⟨c.specialize_at_vanishing_parameter, h, one_mem _⟩
      have r' : entry_condition H B {i | H.wt i ∈ Λ} j b := ⟨c.coroot_bracket_basis, adjoint_mem_marked_fiber c.adj_100 h, p⟩
      exact ⟨_, _, q.mul evr_100, fun v => by rw [AddEquiv.trans_apply, blm_100]; rfl, (BoundedLatticePairs.mul ad_eigenvector_blocks (N := 3)
        ⟨[(i, 1), (j, b), (i, 1)], le_rfl, by simp [r, r'], 1, one_mem _, by simp [mul_assoc]⟩ def_100).mono (by simp; omega) fun _ _ => id⟩
  obtain ⟨symmetric_shear_conjugation, wei_121, p, q, r⟩ := k L exists_square_decomposition_of_quartic
  obtain ⟨t, t1, rfl⟩ := (γ.map B.subtype).exists_factor_cyclic_quotient γ.two a r.G (fun s t z => b s t (by rwa [d, ← q])) p
  exact (r.mul ad_eigenvector_blocks (.tor t1)).mono (by simpa using l1) fun _ _ => id

end PolynomialMethods.growth_subalgebra
