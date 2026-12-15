import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceFactor_M01772
import P.ThetaSeriesLatticeTerm_M92631

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private abbrev fractional_ideal_carrier (S : FractionalIdeal (𝓞 K)⁰ K) :=
  {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}

private abbrev fractional_ideal_space (S : FractionalIdeal (𝓞 K)⁰ K) := {b : K // b ∈ S ∧ b ≠ 0}

omit [NumberField K] in
private theorem unit_mul_mem (S : FractionalIdeal (𝓞 K)⁰ K) (ε : (𝓞 K)ˣ) {a : K} (ha : a ∈ S) :
    (ε : K) * a ∈ S := by
  have h := (S : Submodule (𝓞 K) K).smul_mem (ε : 𝓞 K) ha
  rwa [Algebra.smul_def] at h

omit [NumberField K] in
private theorem unit_smul_mixed_embedding (u : (𝓞 K)ˣ) (x : K) :
    u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by
  rw [mixedEmbedding.unitSMul_smul, map_mul]

private theorem ne_zero_of_mem_fundamental_cone_1 {a : K}
    (h : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) : a ≠ 0 := by
  intro h0
  subst h0
  exact (mixedEmbedding.fundamentalCone.norm_pos_of_mem h).ne' (by simp)

omit [NumberField K] in
private theorem inv_unit_mul_of_mul_eq {a0 a : K} {ε ε0 : (𝓞 K)ˣ} (h : (ε0 : K) * a0 = ε * a) :
    ((ε⁻¹ * ε0 : (𝓞 K)ˣ) : K) * a0 = a := by
  rw [NumberField.Units.coe_mul, mul_assoc, h, ← mul_assoc, ← NumberField.Units.coe_mul,
    inv_mul_cancel, NumberField.Units.coe_one, one_mul]

omit [NumberField K] in
private theorem unit_quotient_mul_cancel (a0 : K) (ε0 ζ : (𝓞 K)ˣ) :
    ((ε0 * ζ⁻¹ : (𝓞 K)ˣ) : K) * ((ζ : K) * a0) = ε0 * a0 := by
  rw [NumberField.Units.coe_mul, mul_assoc, ← mul_assoc (((ζ⁻¹ : (𝓞 K)ˣ)) : K),
    ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one, one_mul]

private theorem unit_ratio_mem_torsion {a0 a : K}
    (ha0 : mixedEmbedding K a0 ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) {ε ε0 : (𝓞 K)ˣ}
    (h : (ε0 : K) * a0 = ε * a) : ε⁻¹ * ε0 ∈ torsion K := by
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion ha0, unit_smul_mixed_embedding,
    inv_unit_mul_of_mul_eq h]
  exact ha

private theorem exists_unit_mul_cone_representative (S : FractionalIdeal (𝓞 K)⁰ K) (b : fractional_ideal_space S) :
    ∃ p : fractional_ideal_carrier S × (𝓞 K)ˣ, ((p.2 : K) * p.1) = b := by
  obtain ⟨h_le_3715, analytic_polynomial_condition_of_special_linear⟩ := b.2
  have hn : mixedEmbedding.norm (mixedEmbedding K (b : K)) ≠ 0 := by
    rw [Ne, mixedEmbedding.norm_eq_zero_iff' ⟨(b : K), rfl⟩, map_eq_zero]
    exact analytic_polynomial_condition_of_special_linear
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hn
  rw [unit_smul_mixed_embedding] at hu
  refine ⟨(⟨(u : K) * b, unit_mul_mem S u h_le_3715, hu⟩, u⁻¹), ?_⟩
  change ((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : K) * b) = b
  rw [← mul_assoc, ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one,
    one_mul]

private def fractional_ideal_unit_action (S : FractionalIdeal (𝓞 K)⁰ K) (p : fractional_ideal_carrier S × (𝓞 K)ˣ) : fractional_ideal_space S :=
  ⟨(p.2 : K) * p.1, unit_mul_mem S p.2 p.1.2.1,
    mul_ne_zero (NumberField.Units.coe_ne_zero _) (ne_zero_of_mem_fundamental_cone_1 p.1.2.2)⟩

private def unit_torsion_decomposition (S : FractionalIdeal (𝓞 K)⁰ K) (g : fractional_ideal_space S → fractional_ideal_carrier S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) (p : fractional_ideal_carrier S × (𝓞 K)ˣ) :
    fractional_ideal_space S × torsion K :=
  (fractional_ideal_unit_action S p, ⟨p.2⁻¹ * (g (fractional_ideal_unit_action S p)).2,
    unit_ratio_mem_torsion (g (fractional_ideal_unit_action S p)).1.2.2 p.1.2.2 (hg (fractional_ideal_unit_action S p))⟩)

private def twist_by_torsion (S : FractionalIdeal (𝓞 K)⁰ K) (g : fractional_ideal_space S → fractional_ideal_carrier S × (𝓞 K)ˣ)
    (q : fractional_ideal_space S × torsion K) : fractional_ideal_carrier S × (𝓞 K)ˣ :=
  (⟨((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1, unit_mul_mem S _ (g q.1).1.2.1, by
      rw [← unit_smul_mixed_embedding]
      exact mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem (g q.1).1.2.2 q.2.2⟩,
    (g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹)

omit [NumberField K] in
private theorem unit_mul_inv_ratio (ε ε0 : (𝓞 K)ˣ) : ε0 * (ε⁻¹ * ε0)⁻¹ = ε := by group

omit [NumberField K] in
private theorem inv_unit_quotient_mul (ζ ε0 : (𝓞 K)ˣ) : (ε0 * ζ⁻¹)⁻¹ * ε0 = ζ := by group

private def unit_torsion_equiv (S : FractionalIdeal (𝓞 K)⁰ K) (g : fractional_ideal_space S → fractional_ideal_carrier S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) : fractional_ideal_carrier S × (𝓞 K)ˣ ≃ fractional_ideal_space S × torsion K where
  toFun := unit_torsion_decomposition S g hg
  invFun := twist_by_torsion S g
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact inv_unit_mul_of_mul_eq (hg (fractional_ideal_unit_action S p))
    · exact unit_mul_inv_ratio p.2 (g (fractional_ideal_unit_action S p)).2
  right_inv q := by
    have h1 : fractional_ideal_unit_action S (twist_by_torsion S g q) = q.1 := by
      apply Subtype.ext
      change (((g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : K) * (((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1) = q.1
      rw [unit_quotient_mul_cancel, hg]
    refine Prod.ext h1 (Subtype.ext ?_)
    change (twist_by_torsion S g q).2⁻¹ * (g (fractional_ideal_unit_action S (twist_by_torsion S g q))).2 = (q.2 : (𝓞 K)ˣ)
    rw [h1]
    exact inv_unit_quotient_mul _ _

theorem tsum_over_cone_and_units (S : FractionalIdeal (𝓞 K)⁰ K) (F : K → ENNReal) :
    ((torsionOrder K : ℕ) : ENNReal) * ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, F b =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∑' ε : (𝓞 K)ˣ, F ((ε : K) * a) := by
  classical
  choose g hg using exists_unit_mul_cone_representative S
  have : Fintype (torsion K) := Fintype.ofFinite _
  have combine_arithmetic_bounds : ∀ b : fractional_ideal_space S, ∑' _ : torsion K, F (b : K) = ((torsionOrder K : ℕ) : ENNReal) * F b := by
    intro b
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torsionOrder,
      Nat.card_eq_fintype_card]
  calc ((torsionOrder K : ℕ) : ENNReal) * ∑' b : fractional_ideal_space S, F b
      = ∑' b : fractional_ideal_space S, ∑' _ : torsion K, F (b : K) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => (combine_arithmetic_bounds b).symm
    _ = ∑' q : fractional_ideal_space S × torsion K, F (q.1 : K) :=
        (ENNReal.tsum_prod' (f := fun q : fractional_ideal_space S × torsion K => F (q.1 : K))).symm
    _ = ∑' p : fractional_ideal_carrier S × (𝓞 K)ˣ, F ((p.2 : K) * p.1) :=
        ((unit_torsion_equiv S g hg).tsum_eq (fun q : fractional_ideal_space S × torsion K => F (q.1 : K))).symm
    _ = _ := ENNReal.tsum_prod' (f := fun p : fractional_ideal_carrier S × (𝓞 K)ˣ => F ((p.2 : K) * p.1))

end graded_family_bound_2

end Deduction_1
