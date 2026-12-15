import P.MemValuationSubringIffOrderNonneg_M36664
import P.PrimeIdealOfPrincipalKernel_M08295
import P.DistLeOfRareResidueError_M24081

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem ResidueFieldSpecialization.exists_composite_laurent_valuation (D : ResidueFieldSpecialization F K g) (j : K →ₐ[F] F⸨X⸩) :
    ∃ P : ValuationSubring K, ∀ y, y ∈ P ↔ 0 ≤ (j y).order ∧ (j y).coeff 0 ∈ D.O := by
  let S := (D.O.comap (constant_coeff_hom j)).map (valuation_subring_of_subalgebra j).subtype
  have h (y : K) : y ∈ S ↔ 0 ≤ (j y).order ∧ (j y).coeff 0 ∈ D.O :=
    ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨mem_valuation_subring_iff_order_nonneg.1 x.2, hx⟩, fun h => ⟨⟨y, mem_valuation_subring_iff_order_nonneg.2 h.1⟩, h.2, rfl⟩⟩
  have pos (y : K) (hy : 0 < (j y).order) : y ∈ S :=
    (h y).2 ⟨hy.le, ((order_pos_iff_coeff_zero hy.le).1 hy).2 ▸ zero_mem _⟩
  refine ⟨⟨S, fun y => ?_⟩, h⟩
  have hi := order_inv_eq_neg_order j y
  rcases lt_trichotomy 0 (j y).order with h0 | h0 | h0
  · exact .inl (pos y h0)
  · rcases eq_or_ne y 0 with rfl | hy
    · exact .inl S.zero_mem
    have e : (j y).coeff 0 * (j y⁻¹).coeff 0 = 1 := (map_mul (constant_coeff_hom j) ⟨y, mem_valuation_subring_iff_order_nonneg.2 h0.le⟩
      ⟨y⁻¹, mem_valuation_subring_iff_order_nonneg.2 (by omega)⟩).symm.trans
        ((congrArg _ (Subtype.ext (mul_inv_cancel₀ hy))).trans (map_one _))
    refine (D.V.mem_or_inv_mem (algebraMap F K ((j y).coeff 0))).imp (fun hV => (h _).2 ⟨h0.le, (D.algebra_map_mem_of_abs_le_one _).1 hV⟩)
      fun hV => (h _).2 ⟨by omega, (D.algebra_map_mem_of_abs_le_one _).1 ?_⟩
    rwa [eq_inv_of_mul_eq_one_right e, map_inv₀]
  · exact .inr (pos _ (by omega))

theorem ideal_factorization_theorem : ideal_factorization_condition_2 := by
  intro cl weierstrass_invariants_and_torsion_mem on F K _ _ _ _ g D j ⟨⟨t, ht⟩, h1, h2⟩
  obtain ⟨P, hP⟩ := D.exists_composite_laurent_valuation j
  have hc := constant_mem_valuation_subring_and_coeff j
  have hR (f : K) (hf : f ∈ D.ring D.φ.1) := (hP f).1 (D.ring_le_of_generators_mem P ((hP _).2 ⟨h1, h2⟩)
    (fun a => (hP _).2 ⟨mem_valuation_subring_iff_order_nonneg.1 (hc a).1, (hc a).2.symm ▸ a.2⟩) hf)
  let ch : D.ring D.φ.1 →+* D.O := ((constant_coeff_hom j).comp ((D.ring D.φ.1).subtype.codRestrict (valuation_subring_of_subalgebra j)
    fun f => mem_valuation_subring_iff_order_nonneg.2 (hR f f.2).1)).codRestrict D.O fun f => (hR f f.2).2
  have hch (a : D.O) : ch ⟨_, (D.generators_mem_ring _).2 a⟩ = a := Subtype.ext (hc a).2
  have hq (f : D.ring D.φ.1) : f ∈ RingHom.ker ch ↔ (j f).coeff 0 = 0 := Subtype.ext_iff
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.O
  have hm : RingHom.ker ch ⊔ Ideal.span {⟨_, (D.generators_mem_ring _).2 π⟩} = (IsLocalRing.maximalIdeal D.O).comap ch := by
    rw [hπ.maximalIdeal_eq, sup_comm, RingHom.ker_eq_comap_bot, ← Ideal.comap_map_of_surjective ch fun a => ⟨_, hch a⟩,
      Ideal.map_span, Set.image_singleton, hch]
  have := D.noetherian_of_normalized_gap_basis weierstrass_invariants_and_torsion_mem
  have := (D.exists_fraction_representation_1 cl weierstrass_invariants_and_torsion_mem on).1
  have := RingHom.ker_isPrime ch
  obtain ⟨s, hs, hs0, u, hu, hd⟩ := prime_ideal_of_principal_kernel D.dist_le_of_rare_residue_error (RingHom.ker ch) _ (D.ker_reduction_eq_span_uniformizer weierstrass_invariants_and_torsion_mem hπ)
    (fun h => hπ.ne_zero ((hch π).symm.trans h)) (hm ▸ Ideal.comap_isPrime _ _)
    ⟨⟨_, (D.generators_mem_ring _).1⟩ - ⟨_, (D.generators_mem_ring _).2 (ch ⟨_, (D.generators_mem_ring _).1⟩)⟩,
      by rw [RingHom.mem_ker, map_sub, hch, sub_self], fun h => D.regular.1 (by
        rw [map_sub, sub_eq_zero] at h
        exact (show D.ρ D.φ = _ from h) ▸ D.residue_mem_range_of_mem_range _ ⟨_, rfl⟩)⟩
  rw [hm, ← neg_mem_iff, neg_sub, Ideal.mem_comap, map_sub, map_one] at hu
  have hw : D.w ((j u).coeff 0) = 1 := (D.is_unit_iff_finite_place_eq_one _).1 (IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ hu)
  have hu0 : (j u).coeff 0 ≠ 0 := fun h => by simp [h] at hw
  have hs1 : s.1 ≠ 0 := fun h => hs0 (by rw [show s = 0 from Subtype.ext h, map_zero])
  have height_ratio_le (f : K) (hf : f ∈ D.ring D.φ.1) (h : (j f).coeff 0 = 0) : u * f / s ∈ D.ring D.φ.1 := by
    obtain ⟨r, hr⟩ := hd ⟨f, hf⟩ ((hq _).2 h)
    rw [show u * f = s * r.1 from congrArg Subtype.val hr, mul_div_cancel_left₀ _ hs1]
    exact r.2
  have hpos := (order_pos_iff_coeff_zero (hR s s.2).1).2 ⟨(map_ne_zero j).2 hs1, (hq s).1 hs⟩
  have unit (f : K) (hf : f ∈ D.ring D.φ.1) (h : (j f).coeff 0 ≠ 0) : f ≠ 0 ∧ (j f).order = 0 :=
    ⟨fun e => h (by simp [e]), (hR f hf).1.eq_of_not_lt' fun e => h ((order_pos_iff_coeff_zero e.le).1 e).2⟩
  refine ⟨s, u, s.2, u.2, ?_, (D.V.valuation_le_one (D.exists_adjoin_lift s)).antisymm
    (not_lt.1 fun h => hs0 ((D.residue_zero_iff_valuation_small _).2 h)), hw, fun f hf => ⟨(hR f hf).1, (hR f hf).2, height_ratio_le f hf⟩⟩
  obtain ⟨a, ha, b, hb, analytic_polynomial_condition_of_special_linear, rfl⟩ := local_order_bound_of_unit j _ (fun f hf => (hR f hf).1) (D.exists_factor_of_residue_zero cl weierstrass_invariants_and_torsion_mem) hpos
    u.2 hu0 height_ratio_le (y := t) (by omega)
  have ha0 : a ≠ 0 := fun e => by simp [e] at ht
  rw [div_eq_mul_inv, order_map_mul_2 j ha0 (inv_ne_zero (unit b hb analytic_polynomial_condition_of_special_linear).1), order_inv_eq_neg_order, (unit b hb analytic_polynomial_condition_of_special_linear).2] at ht
  have h := (hR _ (height_ratio_le a ha ((order_pos_iff_coeff_zero (hR a ha).1).1 (by omega)).2)).1
  rw [div_eq_mul_inv, order_map_mul_2 j (mul_ne_zero (unit u u.2 hu0).1 ha0) (inv_ne_zero hs1), order_inv_eq_neg_order,
    order_map_mul_2 j (unit u u.2 hu0).1 ha0, (unit u u.2 hu0).2] at h
  omega

end w_arith.PolynomialLinearAlgebra_1.Field
