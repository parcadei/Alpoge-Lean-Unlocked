import P.GOfLefschetzAndSymmetricOperators_M91972
import P.ExistsPrimitiveResidueMultiple_M13732
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]

variable (H) in
def coefficient_bound_of_algebraic_independence (t : Fin l → R) : transform_compatible n R := diagonal fun a => (fun k => (H.wt a k : R)) ⬝ᵥ t
theorem coefficient_commutator_identity (t : Fin l → R) (i) : ad H.L R (coefficient_bound_of_algebraic_independence H t *ᵥ Pi.single i 1) = coefficient_bound_of_algebraic_independence H t * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * coefficient_bound_of_algebraic_independence H t := by
  rw [coefficient_bound_of_algebraic_independence, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul, ad_smul_of_comm_ring, coeff_derivative_recurrence]
  ext a b
  by_cases e : H.L.c i a b = 0
  · simp [e]
  · simp [H.transfer_invariant_valuation_predicate _ _ _ e, dotProduct, mul_add, Finset.sum_add_distrib, mul_comm]
theorem coefficient_mem_monomial_circuit (t : Fin l → R) : coefficient_bound_of_algebraic_independence H t ∈ HomogeneousMonomialCircuit H R {0} := fun _ _ h => diagonal_apply_ne _ fun e => h (by simp [e])
theorem Std.paired_bounds_of_standard_representation (σ : Std H) : PairedRepresentationBounds H ℝ := σ.g_of_lefschetz_and_symmetric_operators le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem Std.polynomial_expression_bound_map_of_monomials (σ : Std H) {y : complex_coordinate_condition n ℝ} (hy : LocalProjectiveCoordinates H y) : ∃ t, ad H.L ℝ y = coefficient_bound_of_algebraic_independence H t := by
  choose z hz using fun k => σ.paired_bounds_of_standard_representation.paired_bounds_of_parity_reduction (coefficient_commutator_identity (Pi.single k 1))
  have h1 : ∀ t : Fin l → ℝ, ad H.L ℝ (∑ k, t k • z k) = coefficient_bound_of_algebraic_independence H t := fun t => by
    simp only [ad_sum_1, ad_smul_of_comm_ring, ← hz]
    ext a b
    by_cases e : a = b <;> simp [coefficient_bound_of_algebraic_independence, Matrix.sum_apply, e, dotProduct, Pi.single_apply, mul_comm]
  let ζ := LinearMap.funLeft ℝ ℝ (Subtype.val : {i // H.wt i = 0} → Fin n) ∘ₗ Fintype.linearCombination ℝ z
  have h2 : ∀ (t : Fin l → ℝ) (y : complex_coordinate_condition n ℝ), LocalProjectiveCoordinates H y → (ζ t = fun i => y i.1) → ad H.L ℝ y = coefficient_bound_of_algebraic_independence H t := fun t y a b => by
    rw [← h1]
    refine congrArg _ (funext fun i => ?_)
    by_cases e : H.wt i = 0
    · exact (congrFun b ⟨i, e⟩).symm
    · rw [a i e, σ.paired_bounds_of_standard_representation.ultrametric_theta_torsion_criterion (S := {0}) (y := ∑ k, t k • z k) (by rw [h1]; exact coefficient_mem_monomial_circuit t) e]
  obtain ⟨t, ht⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ζ) (by
    simp [Fintype.card_subtype, σ.rank])).1 ((injective_iff_map_eq_zero _).2 fun t h => funext fun k => by
      obtain ⟨i, hi⟩ := σ.base.1 k
      simpa [ad_zero_2, coefficient_bound_of_algebraic_independence, hi, dotProduct, Pi.single_apply, eq_comm] using congrFun₂ (h2 t 0 (fun _ _ => rfl) h) i i) fun i => y i.1
  exact ⟨t, h2 t y hy ht⟩
theorem Std.adj_100 (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 ∧ finite_scale_index.scaled_mul_mem_filtration H.L ℝ i j ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, finite_scale_index.scaled_mul_mem_filtration H.L ℝ i j ≠ 0 := not_forall.1 fun h => σ.paired_bounds_of_standard_representation.scaled_mul_mem_filtration.ne_zero (det_eq_zero_of_row_eq_zero i h)
  refine ⟨j, by_contra fun e => hj ?_, hj⟩
  have := dot_killing_mul_vec_eq_trace_2 (L := H.L) (R := ℝ) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact this.trans (Finset.sum_eq_zero fun a _ => mul_mem_homogeneous_circuit (S'' := {H.wt i + H.wt j}) (ad_single_mem_homogeneous_circuit (S := {H.wt i}) rfl)
    (ad_single_mem_homogeneous_circuit (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))

variable (H) in
structure InvariantPolynomialCorrespondence (i j : Fin n) (m : ℤ) (ν : Fin l → ℤ) : Prop where
  adj_100 : H.wt i + H.wt j = 0
  ne : m ≠ 0
  two : H.wt i ⬝ᵥ ν = 2
  exists_integral_commutator_expansion : (2 : ℤ) • (H.L.c i * H.L.c j - H.L.c j * H.L.c i) = m • diagonal fun a => H.wt a ⬝ᵥ ν
  norm_sq_mul_pow_le_sum_of_squares : ∀ a, -2 ≤ H.wt a ⬝ᵥ ν ∧ H.wt a ⬝ᵥ ν ≤ 2
  form : ∀ k, 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a k = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i k
theorem Std.homogeneous_triple_comparison (σ : Std H) {i j} (hi : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : ∃ m ν, InvariantPolynomialCorrespondence H i j m ν := by
  have γ := σ.paired_bounds_of_standard_representation
  have hj : H.wt j ≠ 0 := fun a => hi (by simpa [a] using e)
  obtain ⟨j', e', com_109⟩ := σ.adj_100 i
  obtain rfl := H.one j j' (add_left_cancel (e.trans e'.symm)) hj
  obtain ⟨t, ht⟩ := σ.polynomial_expression_bound_map_of_monomials (y := ad H.L ℝ (Pi.single i 1) *ᵥ Pi.single j 1) fun a b => by
    simpa using ad_single_mem_homogeneous_circuit (H := H) (R := ℝ) (S := {H.wt i}) rfl a j fun c => b ((sub_eq_iff_eq_add.1 c).trans e)
  let w : Fin n → (Fin l → ℝ) → ℝ := fun a s => (fun k => (H.wt a k : ℝ)) ⬝ᵥ s
  have tez_100 : ∀ {a b}, H.wt a + H.wt b = 0 → ∀ s, w b s = -w a s := fun h s => by
    simp [w, eq_neg_of_add_eq_zero_right h, dotProduct]
  have twm_100 : ∀ s a, coefficient_bound_of_algebraic_independence H s *ᵥ Pi.single a 1 = w a s • Pi.single a 1 := fun s a => by
    rw [coefficient_bound_of_algebraic_independence, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul]
  have f1 : ∀ s, ∑ a, w a t * w a s = w i s * finite_scale_index.scaled_mul_mem_filtration H.L ℝ i j := fun s => by
    obtain ⟨z, hz⟩ := γ.paired_bounds_of_parity_reduction (coefficient_commutator_identity s)
    have := dot_killing_mul_vec_eq_trace_2 (L := H.L) (ad H.L ℝ (Pi.single i 1) *ᵥ Pi.single j 1) z
    rw [ht, ← hz, ad_skew_adjoint, ad_mul_vec_eq_neg_swap, ← hz, twm_100, mulVec_neg, dotProduct_neg, neg_neg, scaled_pairing_comm, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, diagonal_mul_diagonal,
      trace_diagonal] at this
    rw [← this]; simp
  have m0 : w i t ≠ 0 := fun a => hi (funext fun k => by
    have b := f1 t
    rw [a, zero_mul, Finset.sum_mul_self_eq_zero_iff] at b
    have c := f1 (Pi.single k 1)
    rw [Finset.sum_eq_zero fun a h => by rw [b a h, zero_mul]] at c
    simpa [w] using (mul_eq_zero.1 c.symm).resolve_right com_109)
  have shifted_commutator_sandwich_eq_zero : ∀ a, ad H.L ℝ (ad H.L ℝ (Pi.single i 1) *ᵥ (-(2 * w i t)⁻¹ • Pi.single j 1)) *ᵥ Pi.single a 1 =
      (-(2 * w a t / w i t) / 4) • Pi.single a 1 := fun a => by
    rw [mulVec_smul, ad_smul_of_comm_ring, ht, smul_mulVec, twm_100, smul_smul]
    congr 1; field_simp; ring
  have mul_106 := fun a => weight_bound_and_integrality (L := H.L) (e := Pi.single i 1) (f := -(2 * w i t)⁻¹ • Pi.single j 1) rfl
    (by rw [mulVec_smul _ _ (Pi.single j 1), shifted_commutator_sandwich_eq_zero, smul_comm, tez_100 e]; congr 1; field_simp; ring)
    (by rw [ad_smul_of_comm_ring, smul_pow, γ.mem_of_coordinate_extension j hj, smul_zero]) (by rw [shifted_commutator_sandwich_eq_zero]; congr 1; field_simp; ring) (γ.mem_of_coordinate_extension i hi)
    (by simp) (shifted_commutator_sandwich_eq_zero a)
  choose s hs using σ.base.1
  choose ν hν using fun k => (mul_106 (s k)).2.1
  have n1 : ∀ a, ((H.wt a ⬝ᵥ ν : ℤ) : ℝ) = 2 * w a t / w i t := fun a => by
    have : ∀ k, w (s k) t = t k := fun k => by simp [w, hs, dotProduct, Pi.single_apply]
    generalize w i t = m at hν
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hν, this]
    simp only [w, dotProduct, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have power_growth_estimate_of_le_pow : ∀ a b, (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) a b : ℤ) : ℝ) = coefficient_bound_of_algebraic_independence H t a b := fun a b => by
    rw [← ht, ad_mul_vec_eq_commutator, coeff_derivative_recurrence, coeff_derivative_recurrence]; simp [Matrix.mul_apply]
  have polynomial_bound_by_sixth_power : ∀ a, H.wt a ⬝ᵥ ν ≤ 2 := fun a => by exact_mod_cast (n1 a).trans_le (mul_106 a).1
  refine ⟨(H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i, ν, e, fun a => m0 (by simpa [a, coefficient_bound_of_algebraic_independence] using (power_growth_estimate_of_le_pow i i).symm),
    by exact_mod_cast (n1 i).trans (mul_div_cancel_right₀ _ m0), Matrix.ext fun a b => Int.cast_injective (α := ℝ) ?_,
    fun a => ⟨?_, polynomial_bound_by_sixth_power a⟩, fun k => Int.cast_injective (α := ℝ) ?_⟩
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_mul, power_growth_estimate_of_le_pow, power_growth_estimate_of_le_pow, coefficient_bound_of_algebraic_independence, diagonal_apply_eq,
      diagonal_apply, diagonal_apply]
    split_ifs
    · rw [n1]; exact (mul_div_cancel₀ _ m0).symm
    · simp
  · obtain ⟨b, h, -⟩ := σ.adj_100 a
    have := polynomial_bound_by_sixth_power b
    rw [eq_neg_of_add_eq_zero_right h, neg_dotProduct] at this
    omega
  · have a1 := f1 (Pi.single k 1)
    have a2 := f1 t
    simp only [show ∀ a, w a (Pi.single k 1) = H.wt a k by simp [w]] at a1
    simp only [Int.cast_mul, Int.cast_sum, Int.cast_pow, n1, show ∀ a b : ℝ, 2 * a / w i t * b = 2 / w i t * (a * b) by intros; ring,
      show ∀ a : ℝ, (2 * a / w i t) ^ 2 = (2 / w i t) ^ 2 * (a * a) by intros; ring, ← Finset.mul_sum, a1, a2]
    field_simp
    norm_num
theorem InvariantPolynomialCorrespondence.weight_pairing_identity {i j m ν} (c : InvariantPolynomialCorrespondence H i j m ν) (s : Fin l → ℤ) :
    2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem InvariantPolynomialCorrespondence.localized_indicator_weight_sub_eq {i j m ν} (c : InvariantPolynomialCorrespondence H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem Std.mat_110 (σ : Std H) {i j} (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) :
    ∃ ν, 0 < H.wt i ⬝ᵥ ν ∧ 0 < H.wt j ⬝ᵥ ν := by
  obtain ⟨_, ν, c⟩ := σ.homogeneous_triple_comparison hi (σ.adj_100 i).choose_spec.1
  obtain ⟨_, μ, d⟩ := σ.homogeneous_triple_comparison hj (σ.adj_100 j).choose_spec.1
  have h1 := (c.norm_sq_mul_pow_le_sum_of_squares j).1
  have h2 := (d.norm_sq_mul_pow_le_sum_of_squares i).1
  by_cases h : H.wt j ⬝ᵥ ν = -2 ∧ H.wt i ⬝ᵥ μ = -2
  · have a1 := c.weight_pairing_identity μ
    have a2 := d.weight_pairing_identity ν
    rw [h.2] at a1
    rw [h.1, Finset.sum_congr rfl fun a _ => mul_comm _ _] at a2
    have a3 := fun a => pow_eq_zero_iff two_ne_zero |>.1 <| (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      sq_nonneg (H.wt a ⬝ᵥ ν + H.wt a ⬝ᵥ μ)).1 (by
      simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; omega) a (Finset.mem_univ a)
    refine (e (funext fun k => mul_left_cancel₀ c.localized_indicator_weight_sub_eq.ne' ?_)).elim
    rw [Pi.add_apply, mul_add, ← c.form, show ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 = ∑ a, (H.wt a ⬝ᵥ μ) ^ 2 by omega, ← d.form, ← mul_add,
      ← Finset.sum_add_distrib]
    simp [← add_mul, a3]
  · by_cases k : H.wt j ⬝ᵥ ν = -2
    · exact ⟨(2 : ℤ) • ν + (3 : ℤ) • μ, by simp only [dotProduct_add, dotProduct_smul, c.two, d.two, smul_eq_mul]; omega⟩
    · exact ⟨(3 : ℤ) • ν + (2 : ℤ) • μ, by simp only [dotProduct_add, dotProduct_smul, c.two, d.two, smul_eq_mul]; omega⟩

end finite_scale_index.growth_subalgebra
