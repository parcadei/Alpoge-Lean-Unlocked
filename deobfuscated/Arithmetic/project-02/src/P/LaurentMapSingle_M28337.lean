import P.AnalyticBidiscBound_M31586
import P.ExistsAbsoluteValueExtension_M33677
import P.ResidueSpecializationValuationBound_M62624

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization
open HahnSeries (single)

theorem laurent_shift_cancel {R : Type} [CommRing R] (d : ℕ) (y : R⸨X⸩) :
    single (-1 : ℤ) (1 : R) ^ d * (single (1 : ℤ) (1 : R) ^ d * y) = y := by
  rw [← mul_assoc, ← mul_pow, HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one,
    one_pow, one_mul]

theorem laurent_map_single {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S) (n : ℤ) (a : R) :
    laurent_series_map_add_hom τ (single n a) = single n (τ a) := HahnSeries.map_single τ.toAddMonoidHom.toZeroHom

theorem dedekind_number_field_estimate_2 : regularity_comparison_condition := by
  intro c cl pl weierstrass_invariants_and_torsion_mem on pa F K _ _ _ _ g D j hj
  obtain ⟨s, u, h_lt_54, h_mem_55, hs1, -, hu1, hR⟩ := pa F K g D j hj
  have hei_109 : ∀ n < 1, (j s).coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hs1 ▸ hn)
  have hμ : (j s).coeff 1 ≠ 0 := hs1 ▸ HahnSeries.coeff_order_eq_zero.not.2 fun h => by simp [h] at hs1
  obtain ⟨Ψ, ⟨hΨ, h_loc_5081⟩, -⟩ := c.specializes_to_endomorphism_polynomial.ring_law F (Units.mk0 _ hμ) (j s) rfl hei_109
  have hΦ := (((c.specializes_to_endomorphism_polynomial.submodule_eq_2 F).2 _).2 Ψ hΨ).1
  have hΦs : Ψ.symm (j s) = single 1 1 := by rw [← h_loc_5081, Ψ.symm_apply_apply]
  generalize Ψ.symm = Φ at hΦ hΦs
  have hconst : ∀ a : F, Φ (j (algebraMap F K a)) = single 0 a := fun a => by
    rw [j.commutes, Φ.commutes, algebra_map_eq_single_zero_3]
  have com_102 : ∀ f ∈ D.ring D.φ.1, (Φ (j f)).coeff 0 = (j f).coeff 0 := fun f hf => map_laurent_constant_coeff hΦ (hR f hf).1
  have hunit : IsUnit (⟨_, (hR u h_mem_55).2.1⟩ : D.O) := (D.is_unit_iff_finite_place_eq_one _).2 hu1
  obtain ⟨e, he⟩ := hunit.exists_left_inv
  obtain ⟨E, hE⟩ := analytic_bidisc_bound ((Φ : F⸨X⸩ →+* F⸨X⸩).comp (j : K →+* F⸨X⸩)) D.O (D.ring D.φ.1) hΦs h_mem_55
    ⟨e, e.2, (congrArg (e.1 * ·) (com_102 u h_mem_55)).trans (congrArg Subtype.val he)⟩
    (fun f hf => ⟨(order_eq_of_unit_multiplier_1 hΦ _).symm ▸ (hR f hf).1, (com_102 f hf).symm ▸ (hR f hf).2.1⟩)
    (fun a ha => ⟨_, (D.generators_mem_ring _).2 ⟨a, ha⟩, hconst a⟩)
    (fun f hf h => (hR f hf).2.2 ((com_102 f hf).symm.trans h))
  replace hE : ∀ f, laurent_series_map_add_hom D.O.subtype (E f) = Φ (j f) := hE
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ f n, ((E f).coeff n : F) = (Φ (j f)).coeff n := fun f n => congrArg (·.coeff n) (hE f)
  have hinj : Function.Injective (laurent_series_map_add_hom D.O.subtype) := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (congrArg (·.coeff n) h))
  have h_mem_2178 : E ⟨s, h_lt_54⟩ = single 1 1 := hinj (by rw [hE, laurent_map_single]; exact hΦs)
  have hlo_107 : ∀ a : D.O, E ⟨_, (D.generators_mem_ring _).2 a⟩ = single 0 a := fun a =>
    hinj (by rw [hE, laurent_map_single]; exact hconst a)
  have h_loc_11950 : ∀ f, 0 ≤ (laurent_series_map_add_hom D.τ (E f)).order := fun f => by
    by_contra h
    have h0 : (E f).coeff (laurent_series_map_add_hom D.τ (E f)).order = 0 := Subtype.ext <| (co_mul_vec_eq_map_of_real_mul_vec f _).trans <|
      HahnSeries.coeff_eq_zero_of_lt_order ((not_le.1 h).trans_le ((order_eq_of_unit_multiplier_1 hΦ _).symm ▸ (hR f f.2).1))
    have h1 : (laurent_series_map_add_hom D.τ (E f)).coeff (laurent_series_map_add_hom D.τ (E f)).order = 0 := (congrArg D.τ h0).trans (map_zero _)
    simp [HahnSeries.coeff_order_eq_zero.1 h1] at h
  have hs' : laurent_series_map_add_hom D.τ (E ⟨s, h_lt_54⟩) = single 1 1 := by rw [h_mem_2178, laurent_map_single, map_one]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.O
  obtain ⟨hD, h_loc_19293⟩ := D.exists_fraction_representation_1 cl weierstrass_invariants_and_torsion_mem on
  obtain ⟨j₀, degree_budget⟩ := exists_absolute_value_extension D.dist_le_of_rare_residue_error h_loc_19293 ((laurent_series_map_add_hom D.τ).comp E) (fun f hf => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (D.ker_reduction_eq_span_uniformizer weierstrass_invariants_and_torsion_mem hπ ▸ RingHom.mem_ker.2 hf)
      have hτ : D.τ π = 0 := not_not.1 fun h => hπ.not_isUnit ((map_ne_zero_iff_is_unit D.residue_map_surjective_1 π).1 h)
      rw [RingHom.comp_apply, map_mul, map_mul, hlo_107, laurent_map_single, hτ, map_zero, zero_mul])
    ⟨s, h_lt_54⟩ (by rw [RingHom.comp_apply, hs']; simp) fun r h => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hs'] at h
      have h1 := congrArg HahnSeries.order h
      rw [HahnSeries.order_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_one] at h1
      linarith [h_loc_11950 r]
  replace degree_budget : ∀ f, j₀ (D.dist_le_of_rare_residue_error f) = laurent_series_map_add_hom D.τ (E f) := degree_budget
  let j' : D.L →ₐ[D.κ] D.κ⸨X⸩ := ⟨j₀, fun a => by
    obtain ⟨a, rfl⟩ := D.residue_map_surjective_1 a
    rw [algebra_map_eq_single_zero_3, ← laurent_map_single, ← hlo_107, ← degree_budget, D.residue_const_eq]
    rfl⟩
  have hj' : ∀ f, j' (D.dist_le_of_rare_residue_error f) = laurent_series_map_add_hom D.τ (E f) := degree_budget
  have hs'' : (j' (D.dist_le_of_rare_residue_error ⟨s, h_lt_54⟩)).order = 1 := by rw [hj', hs', HahnSeries.order_single one_ne_zero]
  refine ⟨_, Φ, D.τ, j', hΦ, D.residue_map_surjective_1, ⟨_, hs''⟩, fun f hf => ⟨?_, ?_⟩⟩
  · refine D.residue_specialization_valuation_bound cl pl weierstrass_invariants_and_torsion_mem on j hj j' ⟨s, h_lt_54⟩ ⟨u, h_mem_55⟩
      (fun f => hj' f ▸ ⟨h_loc_11950 f, (E f).coeff 0, ((co_mul_vec_eq_map_of_real_mul_vec f 0).trans (com_102 f f.2)).symm, rfl⟩) (hs'' ▸ one_pos) ?_
      (fun f hf => (hR f hf).2.2) f hf
    have h0 : (E ⟨u, h_mem_55⟩).coeff 0 = ⟨_, (hR u h_mem_55).2.1⟩ := Subtype.ext ((co_mul_vec_eq_map_of_real_mul_vec _ 0).trans (com_102 u h_mem_55))
    rw [hj']
    exact (map_ne_zero_iff_is_unit D.residue_map_surjective_1 _).2 (h0 ▸ hunit)
  · obtain ⟨d, hd⟩ := D.ideal_membership_of_rename_span pl weierstrass_invariants_and_torsion_mem j hj.1 (Or.inl rfl) h_lt_54 (fun _ => hei_109 0 one_pos) f.2 hf
    have h_loc_10644 : D.dist_le_of_rare_residue_error ⟨_, hd⟩ = D.dist_le_of_rare_residue_error ⟨s, h_lt_54⟩ ^ d * D.ρ f := by
      rw [ResidueFieldSpecialization.dist_le_of_rare_residue_error, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul]
      rfl
    refine ⟨single (-1) 1 ^ d * E ⟨_, hd⟩, ?_, ?_⟩
    · rw [← laurent_map_apply, map_mul, map_pow, laurent_map_single, map_one, hE, map_mul, map_mul, map_pow, map_pow, hΦs,
        laurent_shift_cancel]
    · rw [← laurent_map_apply, map_mul, map_pow, laurent_map_single, map_one, ← hj', h_loc_10644, map_mul, map_pow, hj', hs',
        laurent_shift_cancel]

end w_arith.PolynomialLinearAlgebra_1.Field
