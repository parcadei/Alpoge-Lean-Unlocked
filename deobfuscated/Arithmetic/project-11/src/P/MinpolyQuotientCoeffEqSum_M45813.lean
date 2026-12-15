import P.ExistsNumberFieldPresentation_M85350
import P.CoeAevalIntermediateField_M61877

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open NumberField Module Polynomial

variable {F : Type} [Field F] [NumberField F]

def polynomial_order_transform (f : ℤ[X]) (θ : 𝓞 F) (a : ℕ) : 𝓞 F :=
  ∑ i ∈ Finset.range (f.natDegree - a), f.coeff (a + 1 + i) • θ ^ i

omit [NumberField F] in
private theorem polynomial_order_recurrence (f : ℤ[X]) (θ : 𝓞 F) {a : ℕ} (ha : a < f.natDegree) :
    polynomial_order_transform f θ a = polynomial_order_transform f θ (a + 1) * θ + (f.coeff (a + 1) : 𝓞 F) := by
  unfold polynomial_order_transform
  rw [show f.natDegree - a = f.natDegree - (a + 1) + 1 by omega, Finset.sum_range_succ',
    Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a + 1 + (i + 1) = a + 1 + 1 + i by ring, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    ring
  · simp [zsmul_eq_mul]

omit [NumberField F] in
private theorem polynomial_order_zero_of_degree_le (f : ℤ[X]) (θ : 𝓞 F) {a : ℕ} (ha : f.natDegree ≤ a) :
    polynomial_order_transform f θ a = 0 := by
  simp [polynomial_order_transform, Nat.sub_eq_zero_of_le ha]

private theorem minpoly_quotient_coeff_eq_sum {θ : 𝓞 F} {f : ℤ[X]}
    (hf : minpoly ℚ (θ : F) = f.map (algebraMap ℤ ℚ)) (a : ℕ) :
    (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (polynomial_order_transform f θ a) := by
  have exists_weighted_homogeneous_monic_relation : (minpolyDiv ℚ (θ : F)).natDegree + 1 = f.natDegree := by
    rw [natDegree_minpolyDiv_succ (IsIntegral.of_finite ℚ _), hf,
      natDegree_map_eq_of_injective (RingHom.injective_int _)]
  induction h : f.natDegree - a generalizing a with
  | zero =>
    rw [polynomial_order_zero_of_degree_le f θ (by omega), coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  | succ k ih =>
    rw [coeff_minpolyDiv, ih (a + 1) (by omega), polynomial_order_recurrence f θ (a := a) (by omega), hf,
      coeff_map]
    simp only [map_add, map_mul, map_intCast, eq_intCast, RingOfIntegers.coe_eq_algebraMap]
    ring

theorem power_basis_coordinate_orthogonality {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : ArithmeticCoefficients.NumberFieldPresentation F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (l
        : μ × Fin d → ℤ)
    (h : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0) :
    ∑ i, (∑ a : Fin d, l (i, a) • polynomial_order_transform f θ a) * y i = 0 ∧
      (l ≠ 0 → (fun i => ∑ a : Fin d, l (i, a) • polynomial_order_transform f θ a) ≠ 0) := by
  classical
  have hind := NumberFieldNorm_2.linear_independent_powers d θ hT.linearIndependent
  have stable_subspace_of_commuting_span : minpoly ℚ (θ : F) = f.map (algebraMap ℤ ℚ) := by
    refine NumberFieldNorm_2.minpoly_eq_map_of_degree d _ hind f hT.monic hT.natDegree_eq ?_
    rw [← NumberFieldNorm_2.coe_aeval_intermediate_field, hT.aeval_eq_zero]
    rfl
  have hd : 0 < d := hT.finrank_eq ▸ Module.finrank_pos
  set pb := NumberFieldNorm_2.power_basis_of_linear_independent d (θ : F) hind hT.finrank_eq hd
  set b : Basis (Fin d) ℚ F := pb.basis
  have hb : ∀ a, b a = algebraMap (𝓞 F) F θ ^ (a : ℕ) :=
    NumberFieldNorm_2.power_basis_apply d (θ : F) hind hT.finrank_eq hd
  set δ : F := aeval (θ : F) (derivative (minpoly ℚ (θ : F)))
  have hδ : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ (θ : F)).aeval_derivative_ne_zero (minpoly.aeval ℚ _)
  have h_loc_16134 : ∀ a : Fin d, algebraMap (𝓞 F) F (polynomial_order_transform f θ a) = δ * b.traceDual a := by
    intro a
    have e : b.traceDual a = (minpolyDiv ℚ (θ : F)).coeff a / δ :=
      Basis.traceDual_powerBasis_eq pb a
    rw [← minpoly_quotient_coeff_eq_sum stable_subspace_of_commuting_span, e, mul_div_cancel₀ _ hδ]
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ (x : 𝓞 F) a,
      (Δ : ℚ) * Algebra.trace ℚ F (algebraMap (𝓞 F) F x * b.traceDual a) = co x a := by
    intro x a
    have e : (Δ : ℚ) • algebraMap (𝓞 F) F x = ∑ a, (co x a : ℚ) • b a := by
      simpa [hb, map_sum, zsmul_eq_mul, Rat.smul_def] using
        congrArg (algebraMap (𝓞 F) F) (hT.mul_eq_sum_support_product x)
    rw [← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply, Basis.traceDual_traceDual,
      ← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, e, b.repr_sum_self]
  set c : μ → F := fun i => ∑ a, (l (i, a) : ℚ) • b.traceDual a
  have hc : ∀ i, algebraMap (𝓞 F) F (∑ a, l (i, a) • polynomial_order_transform f θ a) = δ * c i := by
    intro i
    simp only [c, map_sum, map_zsmul, h_loc_16134, Finset.mul_sum, mul_smul_comm, Int.cast_smul_eq_zsmul]
  have hz : ∑ i, c i * algebraMap (𝓞 F) F (y i) = 0 := by
    refine b.traceDual.forall_coord_eq_zero_iff.mp fun j => ?_
    rw [Basis.coord_apply, Basis.traceDual_repr_apply, Algebra.traceForm_apply]
    refine (mul_eq_zero.mp ?_).resolve_left (Int.cast_ne_zero.mpr hT.ne_zero : (Δ : ℚ) ≠ 0)
    rw [← Int.cast_zero, ← h j, Fintype.sum_prod_type]
    simp only [c, Int.cast_sum, Int.cast_mul, ← co_mul_vec_eq_map_of_real_mul_vec, Finset.sum_mul, Finset.mul_sum, map_sum,
      hb, smul_mul_assoc, map_smul, smul_eq_mul, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    ring_nf
  refine ⟨RingOfIntegers.coe_injective ?_, fun hl hc0 => hl ?_⟩
  · simp only [map_sum, map_mul, hc, map_zero, mul_assoc, ← Finset.mul_sum, hz, mul_zero]
  · ext ⟨i, a⟩
    have hci : c i = 0 := by
      simpa [hδ] using (hc i).symm.trans (congrArg (algebraMap (𝓞 F) F) (congrFun hc0 i))
    exact_mod_cast Fintype.linearIndependent_iff.mp b.traceDual.linearIndependent _ hci a

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
