module
public import P.ValuationBoundHypothesis_M32602

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.subfield_valuation_compatibility
open scoped NNReal
open IsLocalRing

namespace ProjectiveValuation

variable {K L E F : Type} [Field K] [Field L] [Field E] [Field F]

theorem compositum_map_independent {a : K →+* L} {b : K →+* E} {c : L →+* F} {φ : E →+* F}
    (h : IsCompositum_1 a b c φ) {ι : Type} {x : ι → E} (hx : letI := b.toAlgebra; LinearIndependent K x) :
    letI := c.toAlgebra; LinearIndependent L (φ ∘ x) := by
  classical
  letI := b.toAlgebra; letI := c.toAlgebra
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have := h.2.1 s.card (x ∘ Subtype.val ∘ s.equivFin.symm)
    (hx.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
  exact (linearIndependent_equiv s.equivFin.symm).1 this

theorem valuation_unit_eq_one {M : Type} [Field M] (v : Valuation M ℝ≥0) {x : v.valuationSubring}
    (hx : IsUnit x) : v x = 1 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have hx1 : v x ≤ 1 := (v.mem_valuationSubring_iff _).1 x.2
  have hy1 : v y ≤ 1 := (v.mem_valuationSubring_iff _).1 y.2
  have hxy : v x * v y = 1 := by
    have := congrArg (fun z : v.valuationSubring => v (z : M)) hy
    simpa using this
  by_contra eva_108
  have hlt : v x * v y < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne hx1 eva_108) hy1
  exact hlt.ne hxy

theorem is_unit_of_finite_place_eq_one {M : Type} [Field M] (v : Valuation M ℝ≥0) {x : v.valuationSubring}
    (hx : v x = 1) : IsUnit x := by
  have hx0 : (x : M) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact zero_ne_one hx
  have hinv : (x : M)⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hx, inv_one]
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

theorem residue_eq_zero_of_lt_one {M : Type} [Field M] (v : Valuation M ℝ≥0) {x : v.valuationSubring}
    (hx : v x < 1) : residue v.valuationSubring x = 0 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu => hx.ne (valuation_unit_eq_one v hu)

theorem compositum_valuation_compatibility {a : K →+* L} {b : K →+* E} {c : L →+* F} {ψ : E →+* F}
    (h : IsCompositum_1 a b c ψ) (vK : Valuation K ℝ≥0) (h_loc_18207 : ValuationSubring L) (h_loc_12377 : ValuationSubring E)
    (distinguished_submodule : vK.valuationSubring →+* h_loc_18207) (unit_subspace : vK.valuationSubring →+* h_loc_12377)
    (ha : ∀ x, (distinguished_submodule x : L) = a x) (hb : ∀ x, (unit_subspace x : E) = b x)
    (ι' : ResidueField vK.valuationSubring →+* ResidueField h_loc_18207)
    (hι : ∀ r, ι' (residue _ r) = residue h_loc_18207 (distinguished_submodule r))
    (f : ResidueField h_loc_12377 →+ ResidueField vK.valuationSubring)
    (hf : ∀ r y, f (residue h_loc_12377 (unit_subspace r) * y) = residue _ r * f y)
    {ι : Type} [DecidableEq ι] (β : ι → h_loc_12377) (s : Finset ι) :
    ∀ α : ι → h_loc_18207, ∑ i ∈ s, c (α i) * ψ (β i) = 0 →
      ∑ i ∈ s, residue h_loc_18207 (α i) * ι' (f (residue h_loc_12377 (β i))) = 0 := by
  letI : Algebra K E := b.toAlgebra
  letI : Algebra L F := c.toAlgebra
  refine Finset.strongInduction (p := fun s => ∀ α : ι → h_loc_18207, ∑ i ∈ s, c (α i) * ψ (β i) = 0 →
      ∑ i ∈ s, residue h_loc_18207 (α i) * ι' (f (residue h_loc_12377 (β i))) = 0) ?_ s
  intro s ih α hα
  by_cases hind : LinearIndepOn K (fun i => (β i : E)) (s : Set ι)
  · have hL : LinearIndepOn L (fun i => ψ (β i : E)) (s : Set ι) :=
      compositum_map_independent h (x := fun i : (s : Set ι) => (β i : E)) hind
    rw [linearIndepOn_finset_iff] at hL
    have h0 := hL (fun i => (α i : L))
      (by simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hα)
    refine Finset.sum_eq_zero fun i hi => ?_
    have h_loc_5862 : α i = 0 := Subtype.ext (h0 i hi)
    simp [h_loc_5862]
  · rw [linearIndepOn_finset_iff] at hind
    push_neg at hind
    obtain ⟨g, hg, j, hj, h_ne_zero_181⟩ := hind
    obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => vK (g i)) ⟨j, hj⟩
    have hg₀ : g i₀ ≠ 0 := by
      intro h0
      have hle := hmax j hj
      simp only [h0, map_zero] at hle
      exact h_ne_zero_181 (vK.zero_iff.1 (nonpos_iff_eq_zero.1 hle))
    have hpos : 0 < vK (g i₀) := pos_iff_ne_zero.2 (vK.ne_zero_iff.2 hg₀)
    let k : ι → vK.valuationSubring := fun i =>
      if hi : i ∈ s then ⟨g i / g i₀, by
        rw [Valuation.mem_valuationSubring_iff, map_div₀, div_le_one₀ hpos]
        exact hmax i hi⟩ else 0
    have hk : ∀ i ∈ s, (k i : K) = g i / g i₀ := fun i hi => by simp [k, hi]
    have hk₀ : k i₀ = 1 := Subtype.ext (by rw [hk i₀ hi₀, div_self hg₀]; rfl)
    have h_mem_2124 : ∑ i ∈ s, b (k i) * (β i : E) = 0 := by
      have e : ∀ i ∈ s, b (k i : K) * (β i : E) = (b (g i₀))⁻¹ * (g i • (β i : E)) := by
        intro i hi
        rw [hk i hi, map_div₀, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hg, mul_zero]
    have hrel : ∑ i ∈ s.erase i₀, unit_subspace (k i) * β i = -β i₀ := by
      have h1 : ∑ i ∈ s, unit_subspace (k i) * β i = 0 := by
        apply Subtype.val_injective
        push_cast
        simp only [hb]
        exact h_mem_2124
      rw [← Finset.add_sum_erase s _ hi₀, hk₀, map_one, one_mul] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hE : ∑ i ∈ s.erase i₀, b (k i) * (β i : E) = -(β i₀ : E) := by
      have h2 := congrArg Subtype.val hrel
      push_cast at h2
      simpa only [hb] using h2
    have hcomm : ∀ x, c (a x) = ψ (b x) := fun x => (RingHom.congr_fun h.1 x).symm
    let α' : ι → h_loc_18207 := fun i => α i - distinguished_submodule (k i) * α i₀
    have hsum' : ∑ i ∈ s.erase i₀, c (α' i) * ψ (β i) = 0 := by
      have e1 : ∀ i, c (α' i : L) * ψ (β i) = c (α i) * ψ (β i) - c (α i₀) * ψ (b (k i) * β i) := by
        intro i
        simp only [α']
        push_cast
        simp only [ha, map_sub, map_mul, hcomm]
        ring
      rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, hE,
        map_neg]
      rw [← Finset.add_sum_erase s _ hi₀] at hα
      linear_combination hα
    have h_mem_563 := ih (s.erase i₀) (Finset.erase_ssubset hi₀) α' hsum'
    have hres : ∑ i ∈ s.erase i₀, residue _ (k i) * f (residue h_loc_12377 (β i)) = -f (residue h_loc_12377 (β i₀)) := by
      simp_rw [← hf, ← map_mul, ← map_sum, hrel, map_neg]
    have e2 : ∀ i, residue h_loc_18207 (α' i) * ι' (f (residue h_loc_12377 (β i))) = residue h_loc_18207 (α i) * ι' (f (residue h_loc_12377 (β i)))
        - residue h_loc_18207 (α i₀) * ι' (residue _ (k i) * f (residue h_loc_12377 (β i))) := by
      intro i
      simp only [α', map_sub, map_mul, ← hι]
      ring
    rw [Finset.sum_congr rfl (fun i _ => e2 i), Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum ι', hres,
      map_neg] at h_mem_563
    rw [← Finset.add_sum_erase s _ hi₀]
    linear_combination h_mem_563

end ProjectiveValuation

open ProjectiveValuation in
public theorem projective_valuation_condition : valuation_bound_hypothesis := by
  intro K L E F _ _ _ _ a b c ψ u w h _ huw n α β hint h_loc_18716 hsum
  classical
  let vK : Valuation K ℝ≥0 := u.comap a
  let h_loc_18207 := u.valuationSubring
  let h_loc_12377 := w.valuationSubring
  let distinguished_submodule : vK.valuationSubring →+* h_loc_18207 := (a.comp vK.valuationSubring.subtype).codRestrict h_loc_18207 (fun x => x.2)
  let unit_subspace : vK.valuationSubring →+* h_loc_12377 := (b.comp vK.valuationSubring.subtype).codRestrict h_loc_12377 (fun x => by
    show w (b x) ≤ 1
    rw [← huw]
    exact x.2)
  haveI : IsLocalHom distinguished_submodule := ⟨fun x hx => is_unit_of_finite_place_eq_one vK (valuation_unit_eq_one u hx)⟩
  haveI : IsLocalHom unit_subspace := ⟨fun x hx => is_unit_of_finite_place_eq_one vK (by
    show u (a x) = 1
    rw [huw]
    exact valuation_unit_eq_one w hx)⟩
  letI : Algebra (ResidueField vK.valuationSubring) (ResidueField h_loc_12377) := (ResidueField.map unit_subspace).toAlgebra
  obtain ⟨f, hf1⟩ := Module.Projective.exists_dual_eq_one (ResidueField vK.valuationSubring)
    (one_ne_zero : (1 : ResidueField h_loc_12377) ≠ 0)
  have hf : ∀ r y, f.toAddMonoidHom (residue h_loc_12377 (unit_subspace r) * y) = residue _ r * f.toAddMonoidHom y := by
    intro r y
    simp only [LinearMap.toAddMonoidHom_coe]
    rw [← ResidueField.map_residue]
    change f (algebraMap _ _ _ * y) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  let α₁ : Option (Fin n) → h_loc_18207 := fun o => o.elim (-1) fun i => ⟨α i, (hint i).1⟩
  let β₁ : Option (Fin n) → h_loc_12377 := fun o => o.elim 1 fun i => ⟨β i, (hint i).2⟩
  have hz : ∑ o ∈ Finset.univ, c (α₁ o) * ψ (β₁ o) = 0 := by
    rw [Fintype.sum_option]
    simp [α₁, β₁, hsum]
  have key := compositum_valuation_compatibility h vK h_loc_18207 h_loc_12377 distinguished_submodule unit_subspace (fun _ => rfl) (fun _ => rfl) (ResidueField.map distinguished_submodule)
    (ResidueField.map_residue distinguished_submodule) f.toAddMonoidHom hf β₁ Finset.univ α₁ hz
  rw [Fintype.sum_option] at key
  have house_zero_2 : ∑ i : Fin n, residue h_loc_18207 (α₁ (some i)) *
      ResidueField.map distinguished_submodule (f.toAddMonoidHom (residue h_loc_12377 (β₁ (some i)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases h_loc_18716 i with hi | hi
    · rw [show α₁ (some i) = ⟨α i, (hint i).1⟩ from rfl, residue_eq_zero_of_lt_one u hi, zero_mul]
    · rw [show β₁ (some i) = ⟨β i, (hint i).2⟩ from rfl, residue_eq_zero_of_lt_one w hi, map_zero, map_zero, mul_zero]
  rw [house_zero_2, add_zero] at key
  simp [α₁, β₁, hf1] at key

end w_arith.AbelianHeights_1.Dual.subfield_valuation_compatibility
