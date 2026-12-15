module
public import P.MvPolynomialMulBoundedAdd_M21302

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 IntegralSpecialization

variable {E : FinitelyIndexedField} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ProjectiveImageCriterion
variable (M : ProjectiveImageCriterion g w)

attribute [local instance] polynomial_algebra_structure rational_function_algebra_structure

def generated_subalgebra_condition (m : ℕ) (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)) : Prop :=
  ∃ z : Fin m → gen w, Subalgebra.toSubmodule O = Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) ∧
    M.canonical_indexed_field.Inv_100 m fun i => (z i : E.K)

theorem integral_model_valuation_condition (G : ℕ → ℕ) (h_loc_13705 : intermediate_field_integrality G) {m : ℕ} (hm : Bounded_1 m M.scaled_ball_mean_le_integral)
    {O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)} (hO : M.generated_subalgebra_condition m O) (h_loc_11990 : M.order ≤ O)
    (h_loc_12522 : (O' : Set (gen w)) = root_relation_subgroup (denominator_submodule O (map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral))) :
    M.generated_subalgebra_condition (G m) O' := by
  obtain ⟨z, hz, extended_function_family⟩ := hO
  let PolynomialBranchConditions : Subring E.K := O.toSubring.map (gen w).val.toRingHom
  have h_loc_10103 : (PolynomialBranchConditions : Set E.K) = Subtype.val '' (O : Set (gen w)) := Subring.coe_map _ _
  have hlo_136 : (PolynomialBranchConditions : Set E.K) = Submodule.span (rat_adjoin_range M.multiindex_weight) (Set.range fun i => (z i : E.K)) := by
    rw [h_loc_10103, M.span_image_description z, ← hz]
    rfl
  have hint : ∀ x ∈ gen (Sum.elim M.multiindex_weight fun i => (z i : E.K)), IsIntegral (rat_adjoin_range M.multiindex_weight) x →
      aeval (R := ℤ) M.multiindex_weight M.scaled_ball_mean_le_integral * x ∈ PolynomialBranchConditions := by
    intro x hx hxi
    have hle : gen (Sum.elim M.multiindex_weight fun i => (z i : E.K)) ≤ gen w := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨k | i, rfl⟩
      · rw [Sum.elim_inl, ← coe_multiindex_weight]; exact (M.exists_uniform_pairing_constants k).2
      · exact (z i).2
    let xl : gen w := ⟨x, hle hx⟩
    have hmem : map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral • xl ∈ O := h_loc_11990 (M.scaled_integral_mem_order (M.integral_of_multiindex_weight (x := xl) hxi))
    rw [← SetLike.mem_coe, h_loc_10103]
    refine ⟨_, hmem, ?_⟩
    rw [Algebra.smul_def, IntermediateField.coe_mul, coe_algebra_map_eq_aeval, aeval_map_algebraMap]
  obtain ⟨z₁, h_mem_1510, hz'⟩ := h_loc_13705 M.canonical_indexed_field m (fun i => (z i : E.K)) M.scaled_ball_mean_le_integral PolynomialBranchConditions extended_function_family hm M.aeval_ne_zero_of_invariant_specialization hlo_136 hint
  let z' : Fin (G m) → E.K := z₁
  have h_loc_4613 : (Submodule.span (rat_adjoin_range M.multiindex_weight) (Set.range z') : Set E.K) = Subtype.val '' (O' : Set (gen w)) := by
    rw [h_loc_12522, ← M.exists_power_aeval O M.scaled_ball_mean_le_integral M.aeval_ne_zero_of_invariant_specialization]
    exact hz'
  have hex : ∀ i, ∃ y ∈ O', (y : E.K) = z' i := fun i => by
    have : z' i ∈ Submodule.span (rat_adjoin_range M.multiindex_weight) (Set.range z') := Submodule.subset_span (Set.mem_range_self i)
    rw [← SetLike.mem_coe, h_loc_4613] at this
    exact this
  choose homogeneous_frobenius_lift h_le_1280 h_lt_139 using hex
  have h_loc_20426 : (fun i => (homogeneous_frobenius_lift i : E.K)) = z' := funext h_lt_139
  refine ⟨homogeneous_frobenius_lift, ?_, h_loc_20426 ▸ (h_mem_1510 : M.canonical_indexed_field.Inv_100 (G m) z')⟩
  apply SetLike.coe_injective
  apply Set.image_injective.mpr Subtype.val_injective
  rw [Subalgebra.coe_toSubmodule, ← h_loc_4613, ← M.span_image_description homogeneous_frobenius_lift, h_loc_20426]

theorem model_order_polynomial_bound (G : ℕ → ℕ) (hR : Pol_100.is_adapted_family G) {m : ℕ} (hdim : M.dim ≤ m)
    (exists_weighted_homogeneous_monic_relation : M.minimal.natDegree ≤ m) (hsize : G (2 * g + 1) ≤ m) : M.generated_subalgebra_condition m M.order := by
  have hpos : 0 < M.generic_power_basis.dim := M.generic_power_basis.dim_pos
  have h_le_52 : M.generic_power_basis.dim ≤ m := M.power_basis_dim_eq_nat_degree ▸ exists_weighted_homogeneous_monic_relation
  have h_le_2070 : M.generic_power_basis.dim ≤ g := M.power_basis_dim_eq_nat_degree ▸ M.size.2.2.2.2.2.1.1
  let z : Fin m → gen w := fun i => M.generic_power_basis.basis ⟨i % M.generic_power_basis.dim, Nat.mod_lt _ hpos⟩
  refine ⟨z, ?_, ?_, ?_, fun i => ?_⟩
  · rw [order_eq_span_power_basis]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, by omega⟩, by simp only [z, Nat.mod_eq_of_lt j.2]⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  · show Fintype.card (Fin M.dim) ≤ m
    rw [Fintype.card_fin]; exact hdim
  · show Fintype.card (Fin m) ≤ m
    rw [Fintype.card_fin]
  · have hcoe : (z i : E.K) = M.distinguished_field_element ^ (i % M.generic_power_basis.dim) := by
      simp only [z, PowerBasis.coe_basis, generic_power_basis_gen, IntermediateField.coe_pow, integral_element_coercion]
    have hi : i % M.generic_power_basis.dim ≤ 2 * g + 1 := by
      have := Nat.mod_lt (i : ℕ) hpos; omega
    have h := alg_of_size_mono hsize (M.algebraic_size_of_generator_pow G hR hi)
    rw [← hcoe] at h
    exact h

theorem mapped_polynomial_total_degree_bound : (map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral).totalDegree ≤ 8 * g ^ 2 :=
  (Finset.sup_mono (support_map_subset _ _)).trans M.order_scale_bounded.1

theorem adjoin_multiindex_weight_le : rat_adjoin_range M.multiindex_weight ≤ rat_adjoin_range w := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨k, rfl⟩
  show M.multiindex_weight k ∈ Algebra.adjoin ℚ (Set.range w)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨map (algebraMap ℤ ℚ) (M.base k), by
    show aeval w (map (algebraMap ℤ ℚ) (M.base k)) = M.multiindex_weight k
    rw [aeval_map_algebraMap]; rfl⟩

theorem integral_over_generator_adjoin {x : E.K} (hx : IsIntegral (rat_adjoin_range M.multiindex_weight) x) :
    IsIntegral (rat_adjoin_range w) x := by
  simpa using IsIntegral.map_of_comp_eq (Subalgebra.inclusion M.adjoin_multiindex_weight_le).toRingHom (RingHom.id E.K)
    (RingHom.ext fun _ => rfl) hx

theorem coordinate_integral_over_weight_adjoin (l : ι) : IsIntegral (rat_adjoin_range M.multiindex_weight) (w l) := by
  have h1 : IsIntegral (rat_adjoin_range M.multiindex_weight) ((M.lead : E.K) * w l) := by
    refine ⟨(M.eqn l).map ((M.rat_func_equiv_of_generator : MvPolynomial (Fin M.dim) ℚ →+* rat_adjoin_range M.multiindex_weight).comp
      (map (algebraMap ℤ ℚ))), (M.equation_monic l).map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (rat_adjoin_range M.multiindex_weight) E.K).comp ((M.rat_func_equiv_of_generator : MvPolynomial (Fin M.dim) ℚ →+*
        rat_adjoin_range M.multiindex_weight).comp (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.multiindex_weight).toRingHom :=
      RingHom.ext fun p => by
        show ((M.rat_func_equiv_of_generator (map (algebraMap ℤ ℚ) p) : rat_adjoin_range M.multiindex_weight) : E.K) = aeval M.multiindex_weight p
        rw [coe_polynomial_eq_aeval, aeval_map_algebraMap]
    rw [hc]
    have := (M.polynomial_evaluation_identity_1 (M.eqn l) _).mp (M.integral_polynomial_eq l)
    simpa [nsmul_eq_mul] using this
  have h3 := (isIntegral_algebraMap (R := rat_adjoin_range M.multiindex_weight) (A := E.K)
    (x := algebraMap ℚ (rat_adjoin_range M.multiindex_weight) ((M.lead : ℚ)⁻¹))).mul h1
  have eva_108 : (M.lead : E.K) ≠ 0 := by exact_mod_cast M.one_pos_1.ne'
  have heq : algebraMap (rat_adjoin_range M.multiindex_weight) E.K (algebraMap ℚ (rat_adjoin_range M.multiindex_weight) ((M.lead : ℚ)⁻¹)) *
      ((M.lead : E.K) * w l) = w l := by
    rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ eva_108, one_mul]
  rwa [heq] at h3

theorem integral_over_weight_adjoin_1 {x : E.K} (hx : IsIntegral (rat_adjoin_range w) x) :
    IsIntegral (rat_adjoin_range M.multiindex_weight) x := by
  let T : Subalgebra (rat_adjoin_range M.multiindex_weight) E.K := Algebra.adjoin (rat_adjoin_range M.multiindex_weight) (Set.range w)
  have : Algebra.IsIntegral (rat_adjoin_range M.multiindex_weight) T :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨l, rfl⟩; exact M.coordinate_integral_over_weight_adjoin l)
  have hle : ∀ a ∈ rat_adjoin_range w, a ∈ T := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap q =>
      rw [IsScalarTower.algebraMap_apply ℚ (rat_adjoin_range M.multiindex_weight) E.K]
      exact T.algebraMap_mem _
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  let φ : rat_adjoin_range w →+* T :=
    { toFun := fun a => ⟨a, hle a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have h_loc_6446 : IsIntegral T x := IsIntegral.map_of_comp_eq φ (RingHom.id E.K) (RingHom.ext fun _ => rfl) hx
  exact isIntegral_trans x h_loc_6446

end ProjectiveImageCriterion
end w_arith.number_field_absolute_value_condition_33
