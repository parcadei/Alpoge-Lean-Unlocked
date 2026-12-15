module
public import P.JacobianSystem_M69832
public import P.PairedBoundOfEightDvd_M54836
public import P.AlgOfSizeMono_M36105
public import P.BoundedOfLift_M82447
public import P.TensorNonZeroDivisorCondition_M46201

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.AbelianHeights_1 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

def homogeneous_family_growth_bound (G : ℕ → ℕ) (s N reduction_of_canonical_height_hypotheses : ℕ) : ℕ := N * reduction_of_canonical_height_hypotheses * (G (2 * G (G (2 * G s ^ 2))))!

set_option maxHeartbeats 400000 in
theorem smooth_family_prime_power_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {s : ℕ}
    (T : FramedConeData g M) (hs : FramedConeSizeBound T s) {N : ℕ} (hN : 0 < N) (h_mem_1729 : N ∣ (G s)!)
    {F : ProjectiveChartData T.cone.generated_field_subalgebra (period_scalar_algebra g) g} (hF : T.SmoothHomogeneousFamily N F)
    (h_loc_18213 : ∀ a, ∃ c, F.coord a = period_scalar_of_rank_data_1 M c) (hcard : card F.index_type ≤ s) (i : F.Open)
    (a c : F.index_type) (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)) L]
    [Algebra (localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)) L] (S : Submonoid (k ⊗[ℤ] localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i))) [IsLocalization S L]
    (hk : ((G (2 * G (G (2 * G s ^ 2))))! : k) ≠ 0)
    (h_loc_12207 : ∀ b : localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i), algebraMap (localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)) L b = algebraMap (k ⊗[ℤ] localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)) L (1 ⊗ₜ b))
    (x : exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)) F.coord c) (hx : (x : period_scalar_algebra g) = F.coord a / F.coord c) :
    (1 : L) ⊗ₜ[localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)] x ∈ nonZeroDivisors (L ⊗[localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)] exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)) F.coord c) := by
  obtain ⟨τ, _, y, hy, ι, _, w, π, hw, hπ, exists_det_difference_representation, hl⟩ :=
    smooth_homogeneous_family_bound_1 hG hT T hs hN h_mem_1729 hF h_loc_18213 hcard i c
  choose l hla hlo_200 using hl
  obtain rfl : π (X (l a)) = x := Subtype.ext ((hla a).trans hx.symm)
  have H : ∀ (k' : Type) [Field k'], ((G (2 * G (G (2 * G s ^ 2))))! : k') ≠ 0 →
      (1 : k') ⊗ₜ[ℤ] π (X (l a)) ∈ nonZeroDivisors (k' ⊗[ℤ] exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i)) F.coord c) :=
    fun k' _ hk' => invariant_siegel_family_specialization hG hT.2.2.1 hT.2.1.2.2.2.2.2.2.1
      (FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy) w hw π hπ exists_det_difference_representation (l a) (hlo_200 a) k' hk'
  exact tensor_non_zero_divisor_condition H k L S hk h_loc_12207

theorem smooth_homogeneous_family_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {s : ℕ} (T : FramedConeData g M)
    (hs : FramedConeSizeBound T s) {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (h_mem_1729 : N ∣ (G s)!)
    {F : ProjectiveChartData T.cone.generated_field_subalgebra (period_scalar_algebra g) g} (hF : T.SmoothHomogeneousFamily N F)
    (h_loc_18213 : ∀ a, ∃ c, F.coord a = period_scalar_of_rank_data_1 M c) (hcard : card F.index_type ≤ s) :
    ∀ p : ℕ, p.Prime → homogeneous_family_growth_bound G s N F.reduction_of_canonical_height_hypotheses < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.ResidueFieldSpecialization k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.specialized_polynomial_system T.root ω ∧
        (∀ P, ρ.red (T.cone.coordinate_ring_quotient_mk P) = π (map (Int.castRingHom k) P)) ∧
        ∀ d, ∀ x ∈ ρ.grade d, ∃ P, P.IsWeightedHomogeneous T.cone.weighted_norm_mul_le d ∧ π P = x := by
  classical
  intro p hp hpp k _ _ ω hω
  have hpos : 0 < homogeneous_family_growth_bound G s N F.reduction_of_canonical_height_hypotheses :=
    Nat.mul_pos (Nat.mul_pos hN hF.reduction_prod_pos) (Nat.factorial_pos _)
  have hcast : ((homogeneous_family_growth_bound G s N F.reduction_of_canonical_height_hypotheses : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [homogeneous_family_growth_bound, Nat.cast_mul, ne_eq, mul_eq_zero, not_or] at hcast
  obtain ⟨⟨h_loc_15795, h_loc_9509⟩, hnk⟩ := hcast
  have h_loc_18722 : ¬p ∣ T.N₀ := fun h => h_loc_15795 ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp h_loc_18722 k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.separable_mod_prime p hp h_loc_18722).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have scaled_root_bound : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, h_loc_5765⟩ := T.cone.exists_quotient_polynomial_representative T.prime_condition_4 hsep scaled_root_bound
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.weighted_norm_mul_le) := weightedGradedAlgebra k T.cone.weighted_norm_mul_le
  have blo_104 := T.cone.specialized_ideal_is_homogeneous ω T.root_weighted_homogeneous
  have hden : ∀ i, T.cone.fraction_polynomial_eval T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, FramedConeData.exists_denominator_of_polynomial_relation, Cone.quotient_map_polynomial_identity]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr h_loc_15795)
      fun h => hch _ (T.polynomial_ne_zero_1 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.specialized_polynomial_system T.root ω
    red := T.cone.fraction_polynomial_eval T.root ω
    grade := quotient_degree_piece (weightedHomogeneousSubmodule k T.cone.weighted_norm_mul_le) (T.cone.specialized_polynomial_system T.root ω)
    eventually_filtration_succ_eq := graded_quotient_algebra _ _ blo_104
    adjoin_range_red_eq_top := ?adjoin
    reduction_mem_chart := ?h_arg_12134
    cast_ne_zero_1 := h_loc_9509
    den_reduction_ne_zero := hden
    jacobian_reduction_ne_zero := ?jacobian
    mem_range_of_mem_all_dvr := ?mem_range_of_mem_all_dvr
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun P => rfl, fun d c hc => T.cone.exists_weighted_homogeneous_lift hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.coordinate_ring_quotient_mk (X v), by
        rw [Cone.eval_coordinate_polynomial_eq_quotient, MvPolynomial.map_X]⟩)
  case h_arg_12134 =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.period_scaling_identity hF.local_compatibility hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (weighted_homogeneous_map _ hG))
  case jacobian =>
    intro f
    rw [hF.localized_derivation_coordinates, Cone.eval_coordinate_polynomial_eq_quotient]
    exact fun h => hW _ (hF.swap_index_equiv f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case mem_range_of_mem_all_dvr =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.specialized_polynomial_system T.root ω)
        (N : k)) := (IsUnit.mk0 _ h_loc_15795).map _
    obtain ⟨a, ha⟩ := hxy (hF.index_equiv_1.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.index_equiv_1.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, FramedConeData.exists_denominator_of_polynomial_relation, Cone.quotient_map_polynomial_identity, mul_pow,
      mul_assoc] at ha hb
    have h_loc_21990 := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have h_loc_20233 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp h_loc_21990.2).1
    exact dvd_of_dvd_coprime_power_multiples (fun h => hch T.k₁ (T.polynomial_ne_zero_1 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) h_loc_20233 hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (F.den i), ∃ (m : ℕ) (r : T.cone.generated_field_subalgebra),
        algebraMap T.cone.generated_field_subalgebra _ (F.den i) ^ m * b = algebraMap T.cone.generated_field_subalgebra _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := exists_power_clearing_denominator_1
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.specialized_ideal_membership he h_loc_5765 (F.den i) hB (hden i) L hL
    exact smooth_family_prime_power_bound hG hT T hs hN h_mem_1729 hF h_loc_18213 hcard i a c k L S hnk hcomp _ rfl

end w_arith.AbelianHeights_1.PolynomialRelations_11
