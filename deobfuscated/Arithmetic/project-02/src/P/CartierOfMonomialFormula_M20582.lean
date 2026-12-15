import P.ExistsBihomogeneousCoordinates_M21824

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

namespace ValuedFieldSums

theorem valuation_of_proportional_products {L : Type} [Field L] {n n' k : ℕ} {A a : Fin n → L} {B b : Fin n' → L} {γ : L} {U : ValuationSubring L}
    (h0 : γ ≠ 0) (e : ∀ i j, A i * b j = γ ^ k * a i * B j) (ha : ∀ i, a i ∈ U) (hb : ∀ j, b j ∈ U) {i₀ j₀}
    (u : U.valuation (a i₀) = 1) (u' : U.valuation (b j₀) = 1) : max_valuation_eq_pow_mul_max_valuation U k A B γ := by
  have v : ∀ i j, U.valuation (A i) * U.valuation (b j) = U.valuation γ ^ k * U.valuation (B j) * U.valuation (a i) :=
    fun i j => by rw [← map_mul, e, map_mul, map_mul, map_pow, mul_right_comm]
  have w : U.valuation (A i₀) = U.valuation γ ^ k * U.valuation (B j₀) := by simpa [u, u'] using v i₀ j₀
  refine ⟨h0, i₀, j₀, fun i => ?_, fun j => ?_, w⟩
  · have := v i j₀
    rw [u', mul_one, ← w] at this
    rw [this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (ha i))
  · have := v i₀ j
    rw [u, mul_one, w, mul_assoc, mul_right_inj' (pow_ne_zero _ (by simpa using h0))] at this
    rw [← this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (hb j))

end ValuedFieldSums
open ValuedFieldSums

theorem cartier_of_monomial_formula (_h : CompatibleValuationTuples) : GeneralPosition_1 := by
  classical
  intro K L _ _ _ _ Φ d S
  obtain ⟨f₀, m₀, e₀, s₀, u₀⟩ := exists_projector_unit S
  obtain ⟨t, ht⟩ := ex m₀
  have co := (exists_bihomogeneous_coordinates Φ.toEtaleMarkedSchemeFamily).2.1
  have ne := kernel_coordinate_ne_zero co
  have : ∀ y, ∃ w, combine_projector_height_bounds S.q ⤳ y → w ≠ 0 ∧ has_rational_function_value S.q (e₀ * (Φ.log_abs_eq_neg_weight_mul_ord y / Φ.log_abs_eq_neg_weight_mul_ord (combine_projector_height_bounds S.q))⁻¹) w := fun y => by
    by_cases h : combine_projector_height_bounds S.q ⤳ y
    · have u := place_condition_mul_unit u₀ (order_zero_inv (is_unit_ratio_of_specializes co h))
      obtain ⟨w, hw⟩ := ex u.2.1
      exact ⟨w, fun _ => ⟨(lattice_condition_mul_vec_iff hw).2 u, hw⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose w hw using this
  refine ⟨fun y => d t / w y, fun y h => ?_⟩
  obtain ⟨u, ⟨fs, i₀, us⟩, fr, j₀, prime_condition_of_exponent_one⟩ := Φ.presentation y
  choose a ha using fun i => ex (le h (fs i))
  choose b hb using fun j => ex (le h (fr j))
  have a0 := (lattice_condition_mul_vec_iff (ha i₀)).2 (abs_val_eq_one_of_valuation_eq_one h us)
  have exi_122 := (lattice_condition_mul_vec_iff (hb j₀)).2 (abs_val_eq_one_of_valuation_eq_one h prime_condition_of_exponent_one)
  have key : ∀ f e f' e', Φ.ApproximateInvariantBounds (Φ.log_abs_eq_neg_weight_mul_ord y) f e → has_rational_function_value S.q f f' → has_rational_function_value S.q e e' → ∀ i j,
      S.A i * (e' ^ Φ.k * b j) = d f' ^ Φ.k * a i * S.B j := fun f e f' e' s v v' i j => by
    refine S.cross u f (e * Φ.log_abs_eq_neg_weight_mul_ord y) f' _ _ i j s v (ha i) ?_
    convert mul (pow v' Φ.k) (hb j) using 1
    ring
  have k₀ := key f₀ _ t _ (s₀.trans (by rw [inv_div, mul_assoc, div_mul_cancel₀ _ (ne y)])) ht (hw y h).2
  have wei_121 := (hw y h).1
  have k₁ : ∀ i j, S.A i * b j = (d t / w y) ^ Φ.k * a i * S.B j := fun i j => by
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← k₀, eq_div_iff (pow_ne_zero _ wei_121)]
    ring
  have symmetric_shear_conjugation : d t / w y ≠ 0 := fun z => S.a_ne_zero_1 (funext fun i => by
    have := k₁ i j₀
    rw [z, zero_pow Φ.pos.ne', zero_mul, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right exi_122)
  have t0 : d t ≠ 0 := fun z => symmetric_shear_conjugation (by rw [z, zero_div])
  refine ⟨symmetric_shear_conjugation, fun z h' => ?_, fun f e f' e' s v v' => ?_, insert (u * Φ.s i₀)⁻¹ (insert (u * Φ.log_abs_eq_neg_weight_mul_ord y ^ Φ.k * Φ.r j₀)⁻¹
    (Finset.univ.image (fun i => u * Φ.s i) ∪ Finset.univ.image fun j => u * Φ.log_abs_eq_neg_weight_mul_ord y ^ Φ.k * Φ.r j)),
    ?_, fun U m => ?_⟩
  · have := (hw z h').1
    have := u₀.1
    have := ne y
    have := ne z
    have := ne (combine_projector_height_bounds S.q)
    convert mul (hw z h').2 (exi_104 (hw y h).2 wei_121) using 1 <;> field_simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 S.ideal_finset_identity
    refine mul_right_cancel₀ a0 (mul_right_cancel₀ hj ?_)
    rw [← key f e f' e' s v v', mul_left_comm, k₁, mul_pow]
    ring
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rintro _ (rfl | rfl | ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩)
    exacts [us.2.2, prime_condition_of_exponent_one.2.2, fs i, fr j]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at m
    have map_tensor_action_1 := fun i => normalized_relation_descent (m _ (.inr (.inr (.inl ⟨i, Finset.mem_univ _, rfl⟩)))) (ha i)
    have combine_algebra_blocks := fun j => normalized_relation_descent (m _ (.inr (.inr (.inr ⟨j, Finset.mem_univ _, rfl⟩)))) (hb j)
    exact valuation_of_proportional_products symmetric_shear_conjugation k₁ map_tensor_action_1 combine_algebra_blocks (val_100 a0 (map_tensor_action_1 _) (normalized_relation_descent (m _ (.inl rfl)) (exi_104 (ha _) a0)))
      (val_100 exi_122 (combine_algebra_blocks _) (normalized_relation_descent (m _ (.inr (.inl rfl))) (exi_104 (hb _) exi_122)))

end w_arith.UniformTestBounds.separates_subsets
