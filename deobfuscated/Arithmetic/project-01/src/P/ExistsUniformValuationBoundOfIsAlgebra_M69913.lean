import P.NumberFieldCoordinateConditions_M62711
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.bounded_block_product_decomposition
open MvPolynomial Submodule Matrix Pointwise
open Set (range)
theorem exists_uniform_valuation_bound_of_is_algebraic {S : Type} [CommMonoid S] {w v : S} {t d : ℕ} (h : w * v ^ t = v ^ (t + d)) (a : ℕ) {b : ℕ} (hb : t ≤ b) : w ^ a * v ^ b = v ^ (a * d + b) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, ih, show a * d + (t + e) = t + (a * d + e) by ring, pow_add, ← mul_assoc, h, ← pow_add]
    congr 1; ring
theorem exists_exponential_counting_parameters {n R t : ℕ} (a1 : R + 65536 ≤ n) (ht : t ≤ n + R) : t ≤ (n ^ n ^ n ^ n ^ n).factorial := by
  have n0 : 0 < n := by omega
  have a3 : n ^ 2 ≤ n ^ n ^ n ^ n ^ n := Nat.pow_le_pow_right n0 (le_trans (by omega) (Nat.le_self_pow (Nat.pow_pos n0).ne' n))
  exact (le_trans (by nlinarith) a3).trans (Nat.self_le_factorial _)
variable {ι T : Type}
def coordinate_span (y : T → ι → Q) : Submodule Q (T → Q) := span Q (range fun i z => y z i)
theorem exists_nonzero_theta_product (e : ℕ) (y : T → ι → Q) : span Q (range fun w z => compare_compatible_matrix_images e (y z) w) = coordinate_span y ^ e := by
  rw [coordinate_span, span_pow]
  congr 1
  ext a
  rw [Set.mem_pow]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fun s => ⟨_, w s, rfl⟩, by rw [List.prod_ofFn]; exact funext fun z => Finset.prod_apply _ _ _⟩
  · rintro ⟨f, rfl⟩
    choose w hw using fun s => (f s).2
    refine ⟨w, ?_⟩
    rw [List.prod_ofFn]
    exact funext fun z => ((Finset.prod_apply _ _ _).trans (Finset.prod_congr rfl fun s _ => (congrFun (hw s) z).symm)).symm
def ev (y : T → ι → Q) : MvPolynomial ι Q →ₐ[Q] T → Q := aeval fun i z => y z i
theorem ev_apply_eq_ev_proj (y : T → ι → Q) (P : MvPolynomial ι Q) (z : T) : ev y P z = eval (y z) P := by
  rw [← aeval_eq_eval]
  exact AlgHom.congr_fun (algHom_ext (f := (Pi.evalAlgHom Q (fun _ => Q) z).comp (ev y)) fun i => by simp [ev]) P
theorem map_ev (y : T → ι → Q) (n : ℕ) : (homogeneousSubmodule ι Q n).map (ev y).toLinearMap = coordinate_span y ^ n := by
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow, homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp, coordinate_span]
  congr 3
  exact funext fun i => aeval_X _ _
theorem hom (y : T → ι → Q) (N : Submodule Q (T → Q)) (D : ℕ) (S : Set (MvPolynomial ι Q)) (h : ∀ s ∈ S, ∃ i e, D = i + e ∧ s.IsHomogeneous e ∧ ∀ A : MvPolynomial ι Q, A.IsHomogeneous i → ev y (A * s) ∈ N)
    {P : MvPolynomial ι Q} (hP : P ∈ Ideal.span S) (hD : P.IsHomogeneous D) : ev y P ∈ N := by
  let _i := MvPolynomial.gradedAlgebra (σ := ι) (R := Q)
  have : ∀ A, ev y (DirectSum.decompose (homogeneousSubmodule ι Q) (A * P) D) ∈ N := by
    clear hD
    induction hP using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨i, e, rfl, he, hA⟩ := h s hs
      intro A
      rw [DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule ι Q) he]
      exact hA _ (DirectSum.decompose (homogeneousSubmodule ι Q) A i).2
    | zero => intro A; simp
    | add P P' _ _ a b =>
      intro A
      rw [mul_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]
      exact add_mem (a A) (b A)
    | smul B P _ a => intro A; rw [smul_eq_mul, ← mul_assoc]; exact a _
  have := this 1
  rwa [one_mul, DirectSum.decompose_of_mem_same (homogeneousSubmodule ι Q) hD] at this
theorem rational_matrix_bound_base {e : ℕ} (w : Fin e → ι) : (∏ s, X (w s) : MvPolynomial ι Q).IsHomogeneous e := by
  simpa using IsHomogeneous.prod Finset.univ (fun s => (X (w s) : MvPolynomial ι Q)) (fun _ => 1) fun s _ => isHomogeneous_X Q (w s)
variable [Fintype ι]
theorem exists_quartic_pairing_form (L : AdicLiftingConditions ι) (j : ι × ι) : ∃ F : MvPolynomial ι Q, F.IsHomogeneous 4 ∧ ∀ (r : Q) y, eval (r • y) F = r ^ 4 * exists_computable_theta_level L y y j := by
  refine ⟨∑ w : (Fin 2 → ι) × (Fin 2 → ι), C (L j w) * ((∏ s, X (w.1 s)) * ∏ s, X (w.2 s)), IsHomogeneous.sum _ _ _ fun w _ => ((rational_matrix_bound_base w.1).mul (rational_matrix_bound_base w.2)).C_mul _, fun r y => ?_⟩
  simp only [exists_computable_theta_level, mulVec, dotProduct, exists_ring_model_of_product_independence, compare_compatible_matrix_images, map_sum, map_mul, eval_C, eval_X, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring
theorem exists_homogeneous_of_bounded_polynomial {e : ℕ} (p : OrthogonalTripotentDecomposition e ι) : ∃ F : MvPolynomial ι Q, F.IsHomogeneous e ∧ ∀ y, eval y F = p ⬝ᵥ compare_compatible_matrix_images e y :=
  ⟨∑ w, C (p w) * ∏ s, X (w s), IsHomogeneous.sum _ _ _ fun w _ => (rational_matrix_bound_base w).C_mul _, fun y => by simp [dotProduct, compare_compatible_matrix_images]⟩
variable [AddCommGroup T]
theorem homogeneous_span_bound_of_nullstellensatz {n R β : ℕ} (exists_homogeneous_decomposition_2 : ∀ S : Set (MvPolynomial ι Q), (∀ P ∈ S, ∃ e ≤ R, P.IsHomogeneous e) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y = 0) →
    ∃ t ≤ n, ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span S) {x : T → ι → Q} {L : AdicLiftingConditions ι} (eventually_one_le_weighted_norm_sq : HomogeneousAdditionLaw x L) (matrix_reduction_of_auxiliary_bounds : CutOutInWeight_1 β x) (le : β + 5 ≤ R) :
    ∃ t ≤ n + R, ∃ u : T → Q, (∀ z, u z ≠ 0) ∧ span Q {u} * coordinate_span (fun z => x (2 • z)) * coordinate_span x ^ t = coordinate_span x ^ (t + 4) := by
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (eventually_one_le_weighted_norm_sq.ne 0)
  choose c c0 hc using fun z => eventually_one_le_weighted_norm_sq.add z z
  choose F hF h_arg_10731 using fun i => exists_quartic_pairing_form L (i, o)
  have upper_half_plane_twist : ∀ i (r : Q) z, eval (r • x z) (F i) = r ^ 4 * (c z * x 0 o * x (2 • z) i) := fun i r z => by
    rw [h_arg_10731, hc z, sub_self, ← two_nsmul]
    simp only [Pi.smul_apply, smul_eq_mul, exists_ring_model_of_product_independence]
    ring
  have weighted_residue_average : ∀ i, ev x (F i) = (fun z => c z * x 0 o) * fun z => x (2 • z) i := fun i => funext fun z => by
    have := upper_half_plane_twist i 1 z
    rw [one_smul, one_pow, one_mul] at this
    exact (ev_apply_eq_ev_proj _ _ _).trans this
  obtain ⟨t, ht, hI⟩ := exists_homogeneous_decomposition_2 (range F ∪ {P | P.IsHomogeneous β ∧ ev x P = 0}) (by
    rintro _ (⟨i, rfl⟩ | h)
    exacts [⟨4, by omega, hF i⟩, ⟨β, by omega, h.1⟩]) fun y hy => by_contra fun frame_residual => by
    obtain ⟨z, r, tendsto_inv_pow_at_top_zero, rfl⟩ := matrix_reduction_of_auxiliary_bounds y frame_residual fun p hp => by
      obtain ⟨G, hG, e⟩ := exists_homogeneous_of_bounded_polynomial p
      exact (e y).symm.trans (hy _ (.inr ⟨hG, funext fun z => (ev_apply_eq_ev_proj _ _ _).trans ((e _).trans (hp z))⟩))
    exact eventually_one_le_weighted_norm_sq.ne (2 • z) (funext fun i => (mul_eq_zero.1 ((mul_eq_zero.1 ((upper_half_plane_twist i r z).symm.trans (hy _ (.inl ⟨i, rfl⟩)))).resolve_left (pow_ne_zero _ tendsto_inv_pow_at_top_zero))).resolve_left (mul_ne_zero (c0 z) ho))
  refine ⟨t + β, by omega, fun z => c z * x 0 o, fun z => mul_ne_zero (c0 z) ho, le_antisymm ?_ ?_⟩
  · rw [add_comm _ 4, pow_add (coordinate_span x) 4]
    refine mul_le_mul' ?_ le_rfl
    rw [coordinate_span, span_mul_span, ← map_ev]
    refine span_le.2 ?_
    rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    exact ⟨F i, hF i, weighted_residue_average i⟩
  · rw [← map_ev x (t + β + 4)]
    rintro _ ⟨P, hP, rfl⟩
    refine hom x _ (t + β + 4) _ ?_ (show P ∈ Ideal.span (range F ∪ {P | P.IsHomogeneous β ∧ ev x P = 0}) from ?_) hP
    · rintro _ (⟨i, rfl⟩ | h)
      · refine ⟨t + β, 4, rfl, hF i, fun A hA => ?_⟩
        rw [map_mul, weighted_residue_average, mul_comm (ev x A)]
        exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (subset_span rfl) (subset_span ⟨i, rfl⟩)) ((map_ev x _).le ⟨A, hA, rfl⟩)
      · exact ⟨t + 4, β, by ring, h.1, fun A _ => by rw [map_mul, h.2, mul_zero]; exact zero_mem _⟩
    · have hP : P ∈ homogeneousSubmodule ι Q (t + β + 4) := hP
      rw [← homogeneousSubmodule_one_pow, add_assoc, pow_add, homogeneousSubmodule_one_pow] at hP
      exact Submodule.mul_induction_on hP (fun m hm n _ => Ideal.mul_mem_right _ _ (hI m hm)) fun _ _ => add_mem
omit [Fintype ι] in
theorem exists_bounded_nonvanishing_multiplier {x : T → ι → Q} {t : ℕ} {u : T → Q} (u0 : ∀ z, u z ≠ 0) (h : span Q {u} * coordinate_span (fun z => x (2 • z)) * coordinate_span x ^ t = coordinate_span x ^ (t + 4)) (ν : ℕ) :
    ∃ s, s + t ≤ t * 4 ^ ν ∧ ∃ c : T → Q, (∀ z, c z ≠ 0) ∧ span Q {c} * coordinate_span (fun z => x (2 ^ ν • z)) * coordinate_span x ^ s = coordinate_span x ^ (s + 4 ^ ν) := by
  induction ν with
  | zero => exact ⟨0, by simp, 1, fun _ => one_ne_zero, by simp [← one_eq_span]⟩
  | succ ν ih =>
    obtain ⟨s, hs, c, c0, e⟩ := ih
    let φ : (T → Q) →ₐ[Q] T → Q := AlgHom.pi fun z => Pi.evalAlgHom Q (fun _ => Q) (2 • z)
    have mv : ∀ y : T → ι → Q, (coordinate_span y).map φ.toLinearMap = coordinate_span fun z => y (2 • z) := fun y => by
      rw [coordinate_span, Submodule.map_span, ← Set.range_comp]; rfl
    have e' := congrArg (Submodule.map φ.toLinearMap) e
    rw [Submodule.map_mul, Submodule.map_mul, Submodule.map_pow, Submodule.map_pow, mv, mv, Submodule.map_span, Set.image_singleton] at e'
    simp only [smul_smul, ← pow_succ] at e'
    refine ⟨s * 4 + t, by rw [pow_succ, ← mul_assoc]; omega, u ^ 4 ^ ν * φ c, fun z => mul_ne_zero (pow_ne_zero _ (u0 z)) (c0 _), ?_⟩
    rw [← Set.singleton_mul_singleton, ← span_mul_span, ← Set.singleton_pow, ← span_pow, show s * 4 + t + 4 ^ (ν + 1) = (s + 4 ^ ν) * 4 + t by ring, ← exists_uniform_valuation_bound_of_is_algebraic h s le_rfl, ← exists_uniform_valuation_bound_of_is_algebraic h _ le_rfl,
      mul_pow, mul_pow, ← e', pow_add (span Q {u})]
    exact (show ∀ a b c d e f : Submodule Q (T → Q), a * b * c * (d * e * f) = d * a * (b * c * e) * f from fun _ _ _ _ _ _ => by ring) _ _ _ _ _ _
theorem exists_quartic_duplication_matrix (canonical_height_bound : uniform_height_difference_bound) (exists_homogeneous_decomposition_2 : number_field_absolute_bound_4) {R β : ℕ} {x : T → ι → Q} {L : AdicLiftingConditions ι} (eventually_one_le_weighted_norm_sq : HomogeneousAdditionLaw x L) (matrix_reduction_of_auxiliary_bounds : CutOutInWeight_1 β x) (le : Fintype.card ι + β + 5 ≤ R) (ν a b : ℕ) (hb : exists_ring_maps_with_nilpotent_images 2 R * 4 ^ ν ≤ b) :
    ∃ c : T → Q, (∀ z, c z ≠ 0) ∧ span Q (range fun J z => c z * exists_ring_model_of_product_independence (compare_compatible_matrix_images a (x (2 ^ ν • z))) (compare_compatible_matrix_images b (x z)) J) = span Q (range fun w z => compare_compatible_matrix_images (a * 4 ^ ν + b) (x z) w) := by
  obtain ⟨t, ht, u, u0, h⟩ := homogeneous_span_bound_of_nullstellensatz (fun S => exists_homogeneous_decomposition_2 ι R S (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans le)) eventually_one_le_weighted_norm_sq matrix_reduction_of_auxiliary_bounds ((Nat.add_le_add_right (Nat.le_add_left _ _) 5).trans le)
  obtain ⟨s, hs, c, c0, e⟩ := exists_bounded_nonvanishing_multiplier u0 h ν
  have tendsto_coeff_sum_smul : t ≤ exists_ring_maps_with_nilpotent_images 2 R := (exists_exponential_counting_parameters (canonical_height_bound.2.1 1 R) ht).trans (canonical_height_bound.2.2.1 1 R _ le_rfl)
  refine ⟨c ^ a, fun z => pow_ne_zero _ (c0 z), ?_⟩
  rw [exists_nonzero_theta_product, ← exists_uniform_valuation_bound_of_is_algebraic e a (((Nat.le_add_right s t).trans hs).trans ((Nat.mul_le_mul_right _ tendsto_coeff_sum_smul).trans hb)), mul_pow, ← exists_nonzero_theta_product a, ← exists_nonzero_theta_product b, span_pow, Set.singleton_pow, mul_assoc, span_mul_span, span_mul_span]
  congr 1
  ext f
  constructor
  · rintro ⟨J, rfl⟩
    exact ⟨_, rfl, _, ⟨_, ⟨J.1, rfl⟩, _, ⟨J.2, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, rfl, _, ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩, rfl⟩
    exact ⟨(w, w'), rfl⟩
end CanonicalHeights_1.P.bounded_block_product_decomposition
