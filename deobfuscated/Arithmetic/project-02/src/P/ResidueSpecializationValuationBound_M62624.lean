import P.IdealMembershipOfRenameSpan_M14383

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem ResidueFieldSpecialization.residue_specialization_valuation_bound (D : ResidueFieldSpecialization F K g) (cl : field_extension_type) (pl : AbsoluteValueExtensionLaws) (weierstrass_invariants_and_torsion_mem : Regular_1) (on : matrix_row_condition)
    (j : K →ₐ[F] F⸨X⸩) (hj : D.residue_specialization_compatible j) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) (s u : D.ring D.φ.1)
    (com_102 : ∀ f : D.ring D.φ.1, 0 ≤ (j' (D.dist_le_of_rare_residue_error f)).order ∧
      ∃ c : D.O, (j f).coeff 0 = c ∧ (j' (D.dist_le_of_rare_residue_error f)).coeff 0 = D.τ c)
    (hs : 0 < (j' (D.dist_le_of_rare_residue_error s)).order) (hu : (j' (D.dist_le_of_rare_residue_error u)).coeff 0 ≠ 0)
    (height_ratio_le : ∀ f ∈ D.ring D.φ.1, (j f).coeff 0 = 0 → u * f / s ∈ D.ring D.φ.1) (f : D.V) (hf : regular_at_laurent_place j f.1) :
    regular_at_laurent_place j' (D.ρ f) := by
  rintro P hκ ⟨y, h_loc_22316, hy⟩
  have clear : ∀ ψ v : D.V, ψ.1 ∈ ({D.φ.1, D.φ.1⁻¹} : Set K) → v.1 ∈ D.ring ψ.1 →
      (0 ≤ (j ψ).order → (j v).coeff 0 = 0) → D.ρ ψ ∈ P → P.valuation (D.ρ v) = 1 → D.ρ f ∈ P := by
    intro ψ v hψ wed_100 height_cons_one_le_sum hP h1
    obtain ⟨d, hd⟩ := D.ideal_membership_of_rename_span pl weierstrass_invariants_and_torsion_mem j hj.1 hψ wed_100 height_cons_one_le_sum f.2 hf
    have h := D.residue_mem_of_ring_mem P hκ (f := v ^ d * f) hP hd
    rwa [← P.valuation_le_one_iff, map_mul, map_pow, map_mul, map_pow, h1, one_pow, one_mul,
      P.valuation_le_one_iff] at h
  have hconst : ∀ a, P.valuation (algebraMap D.κ D.L a) ≤ 1 := fun a => (P.valuation_le_one_iff _).2 (hκ a)
  by_cases hφ : D.ρ D.φ ∈ P
  · by_contra hfP
    have split : ∀ a : D.ring D.φ.1, ∃ b : D.ring D.φ.1, (j b).coeff 0 = 0 ∧
        D.dist_le_of_rare_residue_error a = D.dist_le_of_rare_residue_error b + algebraMap D.κ D.L ((j' (D.dist_le_of_rare_residue_error a)).coeff 0) := fun a => by
      obtain ⟨-, c, hc, hc'⟩ := com_102 a
      refine ⟨a - ⟨_, (D.generators_mem_ring _).2 c⟩, ?_, ?_⟩
      · rw [AddSubgroupClass.coe_sub, map_sub, HahnSeries.coeff_sub, hc, (constant_mem_valuation_subring_and_coeff j _).2, sub_self]
      · rw [hc', D.residue_const_eq, map_sub]
        exact (sub_add_cancel _ _).symm
    have small : ∀ b : D.ring D.φ.1, (j b).coeff 0 = 0 → P.valuation (D.dist_le_of_rare_residue_error b) < 1 := fun b hb =>
      ((P.valuation_le_one_iff _).2 (D.residue_mem_of_ring_mem P hκ (f := D.exists_adjoin_lift b) hφ b.2)).lt_of_ne fun h =>
        hfP (clear D.φ (D.exists_adjoin_lift b) (Or.inl rfl) b.2 (fun _ => hb) hφ h)
    have hy0 : y ≠ 0 := fun h => by simp [h] at hy
    have hs0 : D.dist_le_of_rare_residue_error s ≠ 0 := fun h => by simp [h] at hs
    have hs1 : (s : K) ≠ 0 := fun h => hs0 (by rw [show s = 0 from Subtype.ext h, map_zero])
    have hyi : 0 < (j' y⁻¹).order := by rw [order_inv_eq_neg_order]; omega
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, hab⟩ := local_order_bound_of_unit j' D.dist_le_of_rare_residue_error.range
      (by rintro _ ⟨a, rfl⟩; exact (com_102 a).1) (fun y => by
        obtain ⟨a, b, hb, h⟩ := (D.exists_fraction_representation_1 cl weierstrass_invariants_and_torsion_mem on).2 y
        exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, h⟩) hs ⟨u, rfl⟩ hu (by
        rintro _ ⟨a, rfl⟩ ha
        obtain ⟨b, hb, hab⟩ := split a
        refine ⟨⟨_, height_ratio_le b b.2 hb⟩, ?_⟩
        rw [hab, ha, map_zero, add_zero, eq_div_iff hs0, ← map_mul, ← map_mul]
        exact congrArg _ (Subtype.ext (div_mul_cancel₀ _ hs1))) hyi.le
    have analytic_polynomial_condition_of_special_linear : D.dist_le_of_rare_residue_error b ≠ 0 := fun h => by simp [h] at hb
    rw [eq_div_iff analytic_polynomial_condition_of_special_linear] at hab
    have ha : (j' (D.dist_le_of_rare_residue_error a)).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
      rw [← hab, order_map_mul_2 j' (inv_ne_zero hy0) analytic_polynomial_condition_of_special_linear]
      linarith [(com_102 b).1]
    obtain ⟨a', ha', idempotent_1⟩ := split a
    obtain ⟨b', hb', h_ne_zero_1195⟩ := split b
    have h1 : P.valuation (algebraMap D.κ D.L ((j' (D.dist_le_of_rare_residue_error b)).coeff 0)) = 1 := (hconst _).antisymm <| by
      have h := hconst ((j' (D.dist_le_of_rare_residue_error b)).coeff 0)⁻¹
      rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using hb))] at h
    have h2 : P.valuation (D.dist_le_of_rare_residue_error b) = 1 := by
      rw [h_ne_zero_1195, Valuation.map_add_eq_of_lt_right _ (h1 ▸ small b' hb'), h1]
    have h3 := small a' ha'
    rw [ha, map_zero, add_zero] at idempotent_1
    rw [← idempotent_1, ← hab, map_mul, h2, mul_one, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using hy0))] at h3
    exact h3.not_ge ((P.valuation_le_one_iff _).2 h_loc_22316)
  · have hlt : P.valuation (D.ρ D.exi_104) < 1 := by
      rw [D.matrix_reduction_mul_inv, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (P.valuation_le_one_iff _).1 hφ))
    have h_le_170 : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.valuation_generator_eq_one
    refine clear D.exi_104 (1 - D.const ⟨_, hj.2.2⟩ * D.exi_104) (Or.inr rfl)
      (sub_mem (one_mem _) (mul_mem ((D.generators_mem_ring _).2 ⟨_, hj.2.2⟩) (D.generators_mem_ring _).1)) (fun h => ?_)
      ((P.valuation_le_one_iff _).1 hlt.le) (by
        rw [map_sub, map_one, map_mul, ← D.residue_const_eq, Valuation.map_one_sub_of_lt]
        rw [map_mul]
        exact (mul_le_of_le_one_left' (hconst _)).trans_lt hlt)
    change (j (1 - algebraMap F K ((j D.φ.1).coeff 0) * D.exi_104)).coeff 0 = 0
    rw [map_sub, map_mul, HahnSeries.coeff_sub, coeff_zero_mul_of_nonnegative (order_algebra_map_eq_zero j _).ge h, (constant_mem_valuation_subring_and_coeff j _).2,
      ← coeff_zero_mul_of_nonnegative hj.2.1 h, ← map_mul, show D.φ.1 * D.exi_104 = 1 from mul_inv_cancel₀ h_le_170, sub_self]

end w_arith.PolynomialLinearAlgebra_1.Field
