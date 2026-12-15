module
public import P.ProjectorFinitePrimeCondition_M36024

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_arithmetic_condition
open Polynomial

public theorem radical_discriminant_support_holds : radical_discriminant_support := by
  intro F E _ _ _ O s ε ϖ e hs hε he hϖ hunif h_loc_1904 h hh
  classical
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have h_loc_7349 : s ∈ O := by
    rw [← O.valuation_le_one_iff]
    by_contra hlt
    have := one_lt_pow₀ (lt_of_not_ge hlt) he0
    rw [← map_pow, hs, hε] at this
    exact lt_irrefl _ this
  let h_loc_10933 : ValuationSubring F := O.comap (algebraMap F E)
  let φ : h_loc_10933 →+* O := (algebraMap F E).restrict h_loc_10933 O fun x hx => hx
  have hφ : ∀ a : h_loc_10933, (φ a : E) = algebraMap F E a := fun a => rfl
  haveI : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have ha0 : (a : F) ≠ 0 := by
      intro h0
      have := congrArg (fun x : O => (x : E)) hb
      simp [hφ, h0] at this
    have hinv : (a : F)⁻¹ ∈ h_loc_10933 := by
      show algebraMap F E (a : F)⁻¹ ∈ O
      have : (b : E) = algebraMap F E (a : F)⁻¹ := by
        have := congrArg (fun x : O => (x : E)) hb
        simp only [Subring.coe_mul, hφ, OneMemClass.coe_one] at this
        rw [map_inv₀]
        exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this)
      rw [← this]; exact b.2
    have h1 : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha0)
    exact ⟨⟨a, ⟨_, hinv⟩, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  let ρ : IsLocalRing.ResidueField h_loc_10933 →+* IsLocalRing.ResidueField O := IsLocalRing.ResidueField.map φ
  letI : Algebra (IsLocalRing.ResidueField h_loc_10933) (IsLocalRing.ResidueField O) := ρ.toAlgebra
  let s' : O := ⟨s, h_loc_7349⟩
  let exists_subst_hom_preserving_constant : IsLocalRing.ResidueField O := IsLocalRing.residue O s'
  have hρ : ∀ a : h_loc_10933, ρ (IsLocalRing.residue h_loc_10933 a) = IsLocalRing.residue O (φ a) := fun a =>
    IsLocalRing.ResidueField.map_residue φ a
  have h_loc_10644 : ∀ p : h_loc_10933[X], IsLocalRing.residue O (p.eval₂ φ s') = aeval exists_subst_hom_preserving_constant (p.map (IsLocalRing.residue h_loc_10933)) := by
    intro p
    rw [aeval_def, eval₂_map, Polynomial.hom_eval₂]
    congr 1
  have hlt : ∀ x : O, IsLocalRing.residue O x = 0 → O.valuation (x : E) < 1 := fun x hx =>
    (O.valuation_lt_one_iff x).mp ((IsLocalRing.residue_eq_zero_iff x).mp hx)
  have bounded_field_representation_one : ∀ x : O, IsLocalRing.residue O x ≠ 0 → O.valuation (x : E) = 1 := fun x hx => by
    by_contra eva_108
    exact hx ((IsLocalRing.residue_eq_zero_iff x).mpr ((O.valuation_lt_one_iff x).mpr
      (lt_of_le_of_ne (O.valuation_le_one x) eva_108)))
  have h_loc_9500 : ∀ x : O, O.valuation (x : E) = 1 → IsLocalRing.residue O x ≠ 0 := fun x hx h0 => by
    have := hlt x h0
    rw [hx] at this
    exact lt_irrefl _ this
  let ε' : h_loc_10933 := ⟨ε, (O.valuation_le_one_iff _).mp hε.le⟩
  let h_loc_19683 : h_loc_10933 := ⟨ϖ, (O.valuation_le_one_iff _).mp hϖ.le⟩
  have qua_113 : exists_subst_hom_preserving_constant ^ e = ρ (IsLocalRing.residue h_loc_10933 ε') := by
    rw [hρ, ← map_pow]
    congr 1
    exact Subtype.ext hs
  have hε0 : IsLocalRing.residue O (φ ε') ≠ 0 := h_loc_9500 _ hε
  have h_ne_zero_1271 : exists_subst_hom_preserving_constant ≠ 0 := by
    intro h0
    rw [h0, zero_pow he0, hρ] at qua_113
    exact hε0 qua_113.symm
  have hee : (e : IsLocalRing.ResidueField O) ≠ 0 := by
    have := h_loc_9500 (e : O) (by simpa using he)
    simpa using this
  let P0 : (IsLocalRing.ResidueField h_loc_10933)[X] := X ^ e - C (IsLocalRing.residue h_loc_10933 ε')
  have hP0 : aeval exists_subst_hom_preserving_constant P0 = 0 := by
    simp only [P0, map_sub, map_pow, aeval_X, aeval_C, RingHom.algebraMap_toAlgebra, qua_113, sub_self]
  have hint : IsIntegral (IsLocalRing.ResidueField h_loc_10933) exists_subst_hom_preserving_constant := ⟨P0, monic_X_pow_sub_C _ he0, hP0⟩
  obtain ⟨analytic_growth_bound_of_local_estimates, residue_matrix_finset_property⟩ := minpoly.dvd (IsLocalRing.ResidueField h_loc_10933) exists_subst_hom_preserving_constant hP0
  have h_ne_zero_441 : aeval exists_subst_hom_preserving_constant analytic_growth_bound_of_local_estimates ≠ 0 := by
    intro h0
    have hd := congrArg (fun p => aeval exists_subst_hom_preserving_constant (derivative p)) residue_matrix_finset_property
    simp only [P0, derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul, map_add, map_mul,
      minpoly.aeval, h0, mul_zero, zero_mul, add_zero, aeval_C, aeval_X_pow, map_natCast] at hd
    rcases mul_eq_zero.mp hd with h | h
    · exact hee h
    · exact h_ne_zero_1271 (pow_eq_zero_iff'.mp h).1
  have hsurj := Polynomial.map_surjective (IsLocalRing.residue h_loc_10933) IsLocalRing.residue_surjective
  obtain ⟨g, hg⟩ := hsurj (minpoly (IsLocalRing.ResidueField h_loc_10933) exists_subst_hom_preserving_constant)
  obtain ⟨k, hk⟩ := hsurj analytic_growth_bound_of_local_estimates
  have height_ratio_le : ∀ d : h_loc_10933[X], d.map (IsLocalRing.residue h_loc_10933) = 0 → ∃ r, d = C h_loc_19683 * r := by
    intro d hd
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have h0 : IsLocalRing.residue h_loc_10933 (d.coeff i) = 0 := by rw [← coeff_map, hd, coeff_zero]
    have hl : O.valuation (algebraMap F E (d.coeff i)) < 1 := hlt (φ (d.coeff i)) (by rw [← hρ, h0, map_zero])
    by_cases hp : ϖ = 0
    · have h_loc_19828 : O.valuation (algebraMap F E (d.coeff i)) = 0 :=
        le_antisymm (by simpa [hp] using hunif _ hl) zero_le'
      have : ((d.coeff i : h_loc_10933) : F) = 0 := by simpa using h_loc_19828
      exact ⟨0, Subtype.ext (by simp [this])⟩
    · refine ⟨⟨(d.coeff i : F) / ϖ, ?_⟩, Subtype.ext ?_⟩
      · show algebraMap F E _ ∈ O
        rw [← O.valuation_le_one_iff, map_div₀, map_div₀]
        exact div_le_one_of_le₀ (hunif _ hl) zero_le'
      · show (d.coeff i : F) = ϖ * ((d.coeff i : F) / ϖ)
        rw [mul_div_cancel₀ _ hp]
  have h_loc_5497 : (X ^ e - C ε' : h_loc_10933[X]).eval₂ φ s' = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    exact Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hs)
  have exists_residue_derivation_bounds : ∀ n : ℕ, ∀ p : h_loc_10933[X], ((p.eval₂ φ s' : O) : E) ≠ 0 →
      O.valuation (algebraMap F E ϖ) ^ n < O.valuation ((p.eval₂ φ s' : O) : E) →
        ∃ c : F, O.valuation ((p.eval₂ φ s' : O) : E) = O.valuation (algebraMap F E c) := by
    intro n
    induction n with
    | zero =>
      intro p _ hp
      rw [pow_zero] at hp
      exact absurd (O.valuation_le_one _) (not_le.mpr hp)
    | succ n ih =>
      intro p hp0 hp
      by_cases h1 : O.valuation ((p.eval₂ φ s' : O) : E) = 1
      · exact ⟨1, by rw [h1, map_one, map_one]⟩
      have hr0 : IsLocalRing.residue O (p.eval₂ φ s') = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr ((O.valuation_lt_one_iff _).mpr
          (lt_of_le_of_ne (O.valuation_le_one _) h1))
      have scaled_root_bound : aeval exists_subst_hom_preserving_constant (p.map (IsLocalRing.residue h_loc_10933)) = 0 := by rw [← h_loc_10644]; exact hr0
      obtain ⟨rational_matrix_bound_of_similitude, hqb⟩ := minpoly.dvd (IsLocalRing.ResidueField h_loc_10933) exists_subst_hom_preserving_constant scaled_root_bound
      obtain ⟨q, hq⟩ := hsurj rational_matrix_bound_of_similitude
      obtain ⟨r, hr⟩ := height_ratio_le (p - g * q) (by rw [Polynomial.map_sub, Polynomial.map_mul, hg, hq, ← hqb, sub_self])
      obtain ⟨j, hj⟩ := height_ratio_le (X ^ e - C ε' - g * k) (by
        rw [Polynomial.map_sub, Polynomial.map_mul, hg, hk, ← residue_matrix_finset_property]
        simp [P0])
      have e1 : p.eval₂ φ s' = g.eval₂ φ s' * q.eval₂ φ s' + φ h_loc_19683 * r.eval₂ φ s' := by
        have : p = g * q + C h_loc_19683 * r := by rw [← hr]; ring
        rw [this, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C]
      have e2 : (0 : O) = g.eval₂ φ s' * k.eval₂ φ s' + φ h_loc_19683 * j.eval₂ φ s' := by
        have : (X ^ e - C ε' : h_loc_10933[X]) = g * k + C h_loc_19683 * j := by rw [← hj]; ring
        rw [← h_loc_5497, this, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C]
      have val_151 : O.valuation ((k.eval₂ φ s' : O) : E) = 1 := bounded_field_representation_one _ (by rw [h_loc_10644, hk]; exact h_ne_zero_441)
      have spe_100 : k.eval₂ φ s' * p.eval₂ φ s' = φ h_loc_19683 * (k * r - q * j).eval₂ φ s' := by
        rw [eval₂_sub, eval₂_mul, eval₂_mul]
        linear_combination (k.eval₂ φ s') * e1 - (q.eval₂ φ s') * e2
      have h_le_6051 : O.valuation ((p.eval₂ φ s' : O) : E) =
          O.valuation (algebraMap F E ϖ) * O.valuation (((k * r - q * j).eval₂ φ s' : O) : E) := by
        have := congrArg (fun x : O => O.valuation (x : E)) spe_100
        simp only [MulMemClass.coe_mul, map_mul, val_151, one_mul] at this
        exact this
      have h_ne_zero_699 : O.valuation (algebraMap F E ϖ) ≠ 0 := fun h0 =>
        hp0 ((Valuation.zero_iff _).mp (by rw [h_le_6051, h0, zero_mul]))
      have h_loc_11664 : (((k * r - q * j).eval₂ φ s' : O) : E) ≠ 0 := fun h0 =>
        hp0 ((Valuation.zero_iff _).mp (by rw [h_le_6051, h0, map_zero, mul_zero]))
      have hlt' : O.valuation (algebraMap F E ϖ) ^ n < O.valuation (((k * r - q * j).eval₂ φ s' : O) : E) := by
        rw [h_le_6051, pow_succ, mul_comm (O.valuation (algebraMap F E ϖ))] at hp
        exact (mul_lt_mul_iff_of_pos_right (zero_lt_iff.mpr h_ne_zero_699)).mp hp
      obtain ⟨c, hc⟩ := ih _ h_loc_11664 hlt'
      exact ⟨ϖ * c, by rw [h_le_6051, hc, map_mul, map_mul]⟩
  have log_height_linear_family : h ≠ 0 := by rintro rfl; simp at hh
  obtain ⟨i0, mul_vec_mem_kernel, hmax⟩ := h.support.exists_max_image (fun i => O.valuation (algebraMap F E (h.coeff i)))
    (Polynomial.nonempty_support_iff.mpr log_height_linear_family)
  have hc0 : h.coeff i0 ≠ 0 := mem_support_iff.mp mul_vec_mem_kernel
  have hcoeff : ∀ i, O.valuation (algebraMap F E ((h.coeff i0)⁻¹ * h.coeff i)) ≤ 1 := by
    intro i
    by_cases hi : i ∈ h.support
    · rw [map_mul, map_mul, map_inv₀, map_inv₀, ← div_eq_inv_mul]
      exact div_le_one_of_le₀ (hmax i hi) zero_le'
    · rw [notMem_support_iff.mp hi, mul_zero, map_zero, map_zero]
      exact zero_le'
  have hlift : C (h.coeff i0)⁻¹ * h ∈ lifts h_loc_10933.subtype := (lifts_iff_coeff_lifts _).mpr fun n =>
    ⟨⟨(C (h.coeff i0)⁻¹ * h).coeff n, show algebraMap F E _ ∈ O from
      (O.valuation_le_one_iff _).mp (by rw [coeff_C_mul]; exact hcoeff n)⟩, rfl⟩
  obtain ⟨p, hp⟩ := (mem_lifts _).mp hlift
  have h_loc_11643 : ((p.eval₂ φ s' : O) : E) = algebraMap F E (h.coeff i0)⁻¹ * aeval s h := by
    have h1 : ((p.eval₂ φ s' : O) : E) = p.eval₂ ((algebraMap F E).comp h_loc_10933.subtype) s := by
      rw [show ((p.eval₂ φ s' : O) : E) = O.subtype (p.eval₂ φ s') from rfl, Polynomial.hom_eval₂]
      rfl
    rw [h1, ← eval₂_map, hp, aeval_def, eval₂_mul, eval₂_C]
  have eva_108 : ((p.eval₂ φ s' : O) : E) ≠ 0 := by
    rw [h_loc_11643]
    exact mul_ne_zero (by simpa using hc0) hh
  obtain ⟨n, hn⟩ := h_loc_1904 _ eva_108
  obtain ⟨c', hc'⟩ := exists_residue_derivation_bounds n p eva_108 hn
  refine ⟨h.coeff i0 * c', ?_⟩
  have : aeval s h = algebraMap F E (h.coeff i0) * ((p.eval₂ φ s' : O) : E) := by
    rw [h_loc_11643, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  rw [this, map_mul, hc', map_mul, map_mul]

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_arithmetic_condition
