module
public import P.RootRelationSubgroup_M82107
public import P.LatticeEqOfInvariantsEq_M15992

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

private theorem mem_lattice_hom_iff {L₁ L₂ : PeriodPair} {β : ℂ} :
    β ∈ root_relation_subgroup L₁ L₂ ↔ ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice :=
  Iff.rfl

private theorem mul_mem_lattice_endomorphisms {L : PeriodPair} {β β' : ℂ} (hβ : β ∈ root_relation_subgroup L L)
    (hβ' : β' ∈ root_relation_subgroup L L) : β * β' ∈ root_relation_subgroup L L := fun ω hω => by
  simpa [mul_assoc] using hβ _ (hβ' ω hω)

private theorem first_period_ne_zero_1 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem real_lattice_multiplier_is_integer {L : PeriodPair} {β : ℂ} (hβ : β.im = 0) {a k : ℤ}
    (h : β * L.ω₁ = a * L.ω₁ + k * L.ω₂) : k = 0 ∧ β = a := by
  have h_loc_20098 : β = (β.re : ℂ) := Complex.ext (by simp) (by simp [hβ])
  have h0 : (β.re - a) • L.ω₁ + (-(k : ℝ)) • L.ω₂ = 0 := by
    rw [h_loc_20098] at h
    simp only [Complex.real_smul]
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep _ _ h0
  refine ⟨by exact_mod_cast neg_eq_zero.mp h2, ?_⟩
  rw [h_loc_20098, show β.re = a by linarith]
  simp

private def period_integer_subgroup (L : PeriodPair) : AddSubgroup ℤ where
  carrier := {k | ∃ β ∈ root_relation_subgroup L L, ∃ a : ℤ, β * L.ω₁ = a * L.ω₁ + k * L.ω₂}
  add_mem' := by
    rintro k k' ⟨β, hβ, a, h⟩ ⟨β', hβ', a', h'⟩
    exact ⟨β + β', add_mem hβ hβ', a + a', by push_cast; linear_combination h + h'⟩
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  neg_mem' := by
    rintro k ⟨β, hβ, a, h⟩
    exact ⟨-β, neg_mem hβ, -a, by push_cast; linear_combination -h⟩

theorem quadratic_basis_of_complex_multiplication {L : PeriodPair} (h : ∃ γ ∈ root_relation_subgroup L L, ∀ m : ℤ, γ ≠ m) :
    ∃ (ω : ℂ) (t n : ℤ), ω ∈ root_relation_subgroup L L ∧ ω ^ 2 = t * ω - n ∧ t ^ 2 < 4 * n ∧
      ∀ γ ∈ root_relation_subgroup L L, ∃ a b : ℤ, γ = a + b * ω := by
  obtain ⟨γ, hγ, h_le_3720⟩ := h
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (period_integer_subgroup L)
  obtain ⟨ω, hω, a₀, ha₀⟩ : d ∈ period_integer_subgroup L := hd ▸ AddSubgroup.mem_closure_singleton_self d
  have hrep : ∀ β ∈ root_relation_subgroup L L, ∃ a b : ℤ, β = a + b * ω := by
    intro β hβ
    obtain ⟨a, k, hak⟩ := PeriodPair.mem_lattice.mp (hβ _ L.ω₁_mem_lattice)
    have hk : k ∈ period_integer_subgroup L := ⟨β, hβ, a, hak.symm⟩
    rw [hd, AddSubgroup.mem_closure_singleton] at hk
    obtain ⟨n, rfl⟩ := hk
    refine ⟨a - n * a₀, n, ?_⟩
    have h1 : (β - n * ω) * L.ω₁ = ((a - n * a₀ : ℤ) : ℂ) * L.ω₁ := by
      simp only [zsmul_eq_mul] at hak
      push_cast at hak ⊢
      linear_combination (-1 : ℂ) * hak - (n : ℂ) * ha₀
    linear_combination mul_right_cancel₀ (first_period_ne_zero_1 L) h1
  have has_fderiv_at_im_of_has_deriv_at : ω.im ≠ 0 := by
    intro h0
    obtain ⟨-, h_analytic_17⟩ := real_lattice_multiplier_is_integer h0 ha₀
    obtain ⟨a, b, rfl⟩ := hrep γ hγ
    exact h_le_3720 (a + b * a₀) (by rw [h_analytic_17]; push_cast; ring)
  obtain ⟨a, b, hab⟩ := hrep (ω * ω) (mul_mem_lattice_endomorphisms hω hω)
  refine ⟨ω, b, -a, hω, by push_cast; linear_combination hab, ?_, hrep⟩
  have twisted_real_part_cosine_bound := congrArg Complex.re hab
  have h_cont_127 := congrArg Complex.im hab
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at twisted_real_part_cosine_bound h_cont_127
  have hb : (b : ℝ) = 2 * ω.re := by
    apply mul_left_cancel₀ has_fderiv_at_im_of_has_deriv_at
    linarith
  have hpos : 0 < ω.im ^ 2 := by positivity
  have : ((b : ℤ) : ℝ) ^ 2 < 4 * ((-a : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

theorem exists_noninteger_root_relation {F : Type} [Field F] {W : WeierstrassCurve F} {σ : F →+* ℂ}
    {L : PeriodPair} (hL : is_period_pair (W.map σ) L) (h : ¬ complex_curve_condition W σ) :
    ∃ γ ∈ root_relation_subgroup L L, ∀ m : ℤ, γ ≠ m := by
  simp only [complex_curve_condition, not_forall, not_exists] at h
  obtain ⟨L', hL', γ, hγ, eva_108⟩ := h
  have he : L'.lattice = L.lattice :=
    lattice_eq_of_invariants_eq (hL'.1.trans hL.1.symm) (hL'.2.trans hL.2.symm)
  refine ⟨γ, mem_lattice_hom_iff.mpr fun ω hω => ?_, eva_108⟩
  rw [← he] at hω ⊢
  exact hγ ω hω

end Corollaries_1
