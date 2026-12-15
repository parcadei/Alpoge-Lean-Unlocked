import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.EvalWeightedHomogeneousScale_M89706
import P.TransferDerivationBounds_M54870
import P.ExistsLatticeReprOfMem_M83603

namespace DualLieFrames.T.PolynomialSpecialization_6

open Matrix MvPolynomial ComplexArithmetic.K is_dependent_over_set
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : auxiliary_index_type (Fin g) → k}

open MonomialExpansion in
theorem even_theta_translation_formula (h : EvenThetaCharacter r e θ) {m : ℕ} (m0 : m ≠ 0) (a : auxiliary_index_type (Fin g)) {l} (hl : l ∈ NondegenerateAdjointRepresentation (Fin g)) :
    exists_homogeneous_polynomial_over_algebra m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + auxiliary_polynomial_substitution_1 a l)) • exists_homogeneous_polynomial_over_algebra m e θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * witt_pullback _ (exists_coordinate_slice_degree_lt_three b) l = z := by
    obtain ⟨w, rfl⟩ := mem_lattice_iff_int_pair.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, coordinate_slice_eq_pair_index m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← auxiliary_substitution_eq_2, auxiliary_polynomial_substitution_1, polynomial_index_of_pair, dotProduct]⟩
  rw [Pi.smul_apply, exists_homogeneous_polynomial_over_algebra, exists_homogeneous_polynomial_over_algebra, smul_add, add_right_comm, h.eve_101 _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)), ← character_double_eq_one h z, ← h.add,
    ← hz]
  congr 2
  simp only [auxiliary_substitution_eq_2, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem translated_product_eq_scaled {T I : Type} [AddCommGroup T] {x : T → I → k} (h : BihomogeneousAdditionLaw r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, WeightedHomogeneity_1.eval_weighted_homogeneous_scale h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev pairing_eq_zero_of_dot_eq_zero : AddSubgroup ℚ := AddSubgroup.zmultiples 1

theorem mem_integer_image_iff {t : ℚ} : t ∈ pairing_eq_zero_of_dot_eq_zero ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

theorem mem_lattice_iff_int_pair {a : auxiliary_index_type (Fin g)} : a ∈ NondegenerateAdjointRepresentation (Fin g) ↔ (∀ i, a.1 i ∈ pairing_eq_zero_of_dot_eq_zero) ∧ ∀ i, a.2 i ∈ pairing_eq_zero_of_dot_eq_zero := by
  simp only [NondegenerateAdjointRepresentation, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

theorem exists_int_dot_product {u v : Fin g → ℚ} (hu : ∀ i, u i ∈ pairing_eq_zero_of_dot_eq_zero) (wed_100 : ∀ i, v i ∈ pairing_eq_zero_of_dot_eq_zero) : u ⬝ᵥ v ∈ pairing_eq_zero_of_dot_eq_zero :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := mem_integer_image_iff.1 (hu i)
    obtain ⟨y, hy⟩ := mem_integer_image_iff.1 (wed_100 i)
    exact mem_integer_image_iff.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

theorem auxiliary_substitution_mem {a b : auxiliary_index_type (Fin g)} (ha : a ∈ NondegenerateAdjointRepresentation (Fin g)) (hb : b ∈ NondegenerateAdjointRepresentation (Fin g)) : auxiliary_polynomial_substitution_1 a b ∈ pairing_eq_zero_of_dot_eq_zero :=
  sub_mem (exists_int_dot_product (mem_lattice_iff_int_pair.1 ha).1 (mem_lattice_iff_int_pair.1 hb).2) (exists_int_dot_product (mem_lattice_iff_int_pair.1 ha).2 (mem_lattice_iff_int_pair.1 hb).1)

theorem mem_nondegenerate_representation {a : auxiliary_index_type (Fin g)} (h : ∀ w ∈ NondegenerateAdjointRepresentation (Fin g), auxiliary_polynomial_substitution_1 w a ∈ pairing_eq_zero_of_dot_eq_zero) : a ∈ NondegenerateAdjointRepresentation (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ pairing_eq_zero_of_dot_eq_zero := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine mem_lattice_iff_int_pair.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [auxiliary_polynomial_substitution_1] using h (0, Pi.single i 1) (mem_lattice_iff_int_pair.2 ⟨fun _ => zero_mem _, s i⟩)
  · simpa [auxiliary_polynomial_substitution_1] using h (Pi.single i 1, 0) (mem_lattice_iff_int_pair.2 ⟨s i, fun _ => zero_mem _⟩)

theorem auxiliary_substitution_smul_left (t : ℚ) (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 (t • a) b = t * auxiliary_polynomial_substitution_1 a b := by
  simp [auxiliary_polynomial_substitution_1, mul_sub]

theorem auxiliary_pairing_smul_right (t : ℚ) (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 a (t • b) = t * auxiliary_polynomial_substitution_1 a b := by
  simp [auxiliary_polynomial_substitution_1, mul_sub]

theorem auxiliary_substitution_add_left (a a' b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 (a + a') b = auxiliary_polynomial_substitution_1 a b + auxiliary_polynomial_substitution_1 a' b := by
  simp only [auxiliary_polynomial_substitution_1, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem auxiliary_substitution_skew (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 a b = -auxiliary_polynomial_substitution_1 b a := by
  simp only [auxiliary_polynomial_substitution_1, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem auxiliary_substitution_zero (b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 0 b = 0 := by simp [auxiliary_polynomial_substitution_1]

theorem exists_slice_modulo {M : ℕ} (hM : M ≠ 0) {u : auxiliary_index_type (Fin g)} (hu : M • u ∈ NondegenerateAdjointRepresentation (Fin g)) :
    ∃ b : FiniteRelationWitnesses (Fin g) M, u - exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ pairing_eq_zero_of_dot_eq_zero → ∃ j : Fin M, t - (j : ℚ) / M ∈ pairing_eq_zero_of_dot_eq_zero := fun t ht => by
    obtain ⟨z, hz⟩ := mem_integer_image_iff.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, mem_integer_image_iff.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((mem_lattice_iff_int_pair.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((mem_lattice_iff_int_pair.1 hu).2 i)
  exact ⟨(b₁, b₂), mem_lattice_iff_int_pair.2 ⟨h₁, h₂⟩⟩

section
variable (h : EvenThetaCharacter r e θ)
include h

theorem aeval_sum_eq_zero_iff_coeff : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem character_mul_neg_2 (t : ℚ) : e t * e (-t) = 1 := by rw [← h.add, add_neg_cancel, aeval_sum_eq_zero_iff_coeff h]

theorem affine_derivative_ne_zero (t : ℚ) : e t ≠ 0 := left_ne_zero_of_mul_eq_one (character_mul_neg_2 h t)

theorem character_nat_mul (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [aeval_sum_eq_zero_iff_coeff h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

theorem character_int_mul_eq_one_iff (z : ℤ) (t : ℚ) : e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← character_nat_mul h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := character_mul_neg_2 h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

theorem character_double_eq_one {t : ℚ} (ht : t ∈ pairing_eq_zero_of_dot_eq_zero) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := mem_integer_image_iff.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, character_int_mul_eq_one_iff h, this, one_pow]

theorem integral_of_prime_tests (he : coefficient_degree_condition e) {m : ℕ} (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ pairing_eq_zero_of_dot_eq_zero)
    (h₁ : e (2 * t) = 1) : t ∈ pairing_eq_zero_of_dot_eq_zero := by
  obtain ⟨z, hz⟩ := mem_integer_image_iff.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by rw [hz]; field_simp, character_int_mul_eq_one_iff h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact mem_integer_image_iff.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

theorem con_101 (h₀ : (r : k) ≠ 0) (hs : coefficient_order_condition r θ) (he : coefficient_degree_condition e) {a : auxiliary_index_type (Fin g)}
    (ha : r • a ∈ NondegenerateAdjointRepresentation (Fin g)) {c : k} (hc : exists_homogeneous_polynomial_over_algebra (r ^ 2) e θ a = c • exists_homogeneous_polynomial_over_algebra (r ^ 2) e θ 0) :
    a ∈ NondegenerateAdjointRepresentation (Fin g) := by
  have tendsto_inv_pow_at_top_zero : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 tendsto_inv_pow_at_top_zero
  have hl : r ^ 2 • a ∈ NondegenerateAdjointRepresentation (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ NondegenerateAdjointRepresentation (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * auxiliary_polynomial_substitution_1 u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, evr_100, blm_100⟩ := hs u
    obtain ⟨b, hb⟩ := exists_slice_modulo (pow_ne_zero 2 tendsto_inv_pow_at_top_zero) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem evr_100 r))
    have p1 := h.eve_101 (exists_coordinate_slice_degree_lt_three b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (exists_coordinate_slice_degree_lt_three b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ blm_100)
    have projection_eq_of_bracket_eq_zero := congrFun hc b
    simp only [exists_homogeneous_polynomial_over_algebra, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at projection_eq_of_bracket_eq_zero
    rw [add_comm, h.eve_101 _ _ hl, auxiliary_substitution_skew _ 0, auxiliary_substitution_zero, neg_zero, aeval_sum_eq_zero_iff_coeff h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at projection_eq_of_bracket_eq_zero
    have transpose_mul_form_eq_form_mul : auxiliary_polynomial_substitution_1 β (r ^ 2 • a) ∈ pairing_eq_zero_of_dot_eq_zero := by
      have := auxiliary_substitution_mem evr_100 ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, auxiliary_substitution_smul_left, ← auxiliary_pairing_smul_right, Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have closed_pair_orbit_bound := character_double_eq_one h (sub_mem (auxiliary_substitution_mem hb hl) transpose_mul_form_eq_form_mul)
    have mul_vec_mem : auxiliary_polynomial_substitution_1 u (r ^ 2 • a) = auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (r ^ 2 • a) +
        (auxiliary_polynomial_substitution_1 (u + β - exists_coordinate_slice_degree_lt_three b) (r ^ 2 • a) - auxiliary_polynomial_substitution_1 β (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← auxiliary_substitution_add_left, add_sub_cancel, auxiliary_substitution_add_left, add_sub_cancel_right]
    rw [mul_vec_mem, mul_add, h.add, closed_pair_orbit_bound, mul_one, ← projection_eq_of_bracket_eq_zero, h.add, two_mul, h.add]
    ring
  have com_109 := key 0 (by simp)
  rw [auxiliary_substitution_zero, mul_zero, aeval_sum_eq_zero_iff_coeff h, mul_one] at com_109
  refine mem_nondegenerate_representation fun w hw => integral_of_prime_tests h he h₀ ?_ ?_
  · rw [← auxiliary_pairing_smul_right, Nat.cast_smul_eq_nsmul]
    exact auxiliary_substitution_mem hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← com_109, mul_eq_left₀ (affine_derivative_ne_zero h _), auxiliary_substitution_smul_left, ← Nat.cast_smul_eq_nsmul ℚ, auxiliary_pairing_smul_right, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem proportional_add_of_proportional_1 {T I : Type} [AddCommGroup T] {x : T → I → k} (h : BihomogeneousAdditionLaw r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, translated_product_eq_scaled h e]
  ring

theorem inj (h : EvenThetaCharacter r e θ) (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : coefficient_order_condition r θ) (he : coefficient_degree_condition e)
    {a : auxiliary_index_type (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ NondegenerateAdjointRepresentation (Fin g)) {c : k}
    (hc : exists_homogeneous_polynomial_over_algebra (r ^ 2) e θ a = c • exists_homogeneous_polynomial_over_algebra (r ^ 2) e θ 0) : a ∈ NondegenerateAdjointRepresentation (Fin g) := by
  have L := substitution_addition_law h hr.two_le h₀ hs
  have eve_101 := fun a l hl => even_theta_translation_formula h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => con_101 h h₀ hs he (a := a) ha (c := c) hc
  generalize exists_homogeneous_polynomial_over_algebra (r ^ 2) e θ = x at L eve_101 st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => proportional_add_of_proportional_1 L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := translated_product_eq_scaled L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have shifted_commutator_sandwich_eq_zero := q w w
    have mul_106 := q w (y - w)
    rw [e1, sub_self] at shifted_commutator_sandwich_eq_zero
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at mul_106
    rw [shifted_commutator_sandwich_eq_zero, mul_106]
  have z0 := C0 0
  have it : ∀ n : ℕ, ∃ K : k, ∀ y, x (y + n • a) = (K * (C y / C 0) ^ n) • x y := fun n => by
    induction n with
    | zero => exact ⟨1, fun y => by simp⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K * C (n • a), fun y => ?_⟩
      rw [succ_nsmul, ← add_assoc, add_comm _ a, hC, hK, smul_smul, eq_div_of_mul_eq z0 (ad y _)]
      congr 1
      ring
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (eve_101 0 _ ha))
  rw [div_self z0, one_pow, mul_one, auxiliary_substitution_zero, add_zero] at K1
  have four : r ^ 4 • a ∈ NondegenerateAdjointRepresentation (Fin g) := mem_nondegenerate_representation fun l hl => integral_of_prime_tests h he hm (by
    rw [← auxiliary_pairing_smul_right, Nat.cast_smul_eq_nsmul, smul_comm]
    exact auxiliary_substitution_mem hl (nsmul_mem ha _)) (by
    have shifted_commutator_sandwich_eq_zero := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (eve_101 _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (affine_derivative_ne_zero h _), ← exists_uniform_valuation_bound_of_is_algebraic, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, auxiliary_substitution_smul_left, ← Nat.cast_smul_eq_nsmul ℚ, auxiliary_pairing_smul_right, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at shifted_commutator_sandwich_eq_zero
    have mul_106 := eve_101 a l hl
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := eve_101 0 l hl
    have scaled_product_le_scaled_sq := hC 0
    rw [add_zero] at scaled_product_le_scaled_sq
    rw [zero_add, auxiliary_substitution_zero, add_zero] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    rw [hC, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, smul_smul, smul_smul, shifted_commutator_sandwich_eq_zero, mul_add, h.add, auxiliary_substitution_skew a] at mul_106
    have connected_invariant_open_comparison : e ((r ^ 2 : ℕ) ^ 2 * auxiliary_polynomial_substitution_1 l a) = e ((r ^ 2 : ℕ) ^ 2 * -auxiliary_polynomial_substitution_1 l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (affine_derivative_ne_zero h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ mul_106)
    have card_orthogonal_set_le := character_mul_neg_2 h ((r ^ 2 : ℕ) ^ 2 * auxiliary_polynomial_substitution_1 l a)
    rw [← mul_neg, ← connected_invariant_open_comparison, ← h.add] at card_orthogonal_set_le
    rw [← card_orthogonal_set_le, ← Nat.cast_smul_eq_nsmul ℚ, auxiliary_pairing_smul_right]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ NondegenerateAdjointRepresentation (Fin g) → a ∈ NondegenerateAdjointRepresentation (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end DualLieFrames.T.PolynomialSpecialization_6
