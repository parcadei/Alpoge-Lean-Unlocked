module
public import P.WeightedIrreducibilityBounds_M30832
public import P.MapAevalEqZeroOfKerLe_M05139

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.abs_value_valuation_compatibility_2
open PrimeLocalAnalysis
variable {p m d : ℕ}

theorem refl_trans_gen_cov_by_of_finite_interval {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite)
    (le : a ≤ b) : Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  let := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  refine ((le_iff_reflTransGen_covBy (x := (⟨a, le_rfl, le⟩ : Set.Icc a b))
    (y := ⟨b, le, le_rfl⟩)).1 le).lift Subtype.val fun x y h => ⟨h.1, fun c hx hy => ?_⟩
  exact h.2 (c := ⟨c, x.2.1.trans hx.le, hy.le.trans y.2.2⟩) hx hy
def gen (g : fib_100 p m) (j : Fin d → ℕ) (l : Fin d) : weighted_polynomial_submodule_of_lattice_pairs p m :=
  (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • exists_fraction_of_adjoin_eq g l
theorem frame_generator_lift_property (g : fib_100 p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ exists_rational_shift_diagonal g j :=
  le_iSup (fun l : Fin d => homogeneous_gluing_base_change (exists_fraction_of_adjoin_eq g l) (j l)) l (Submodule.mem_span_singleton_self _)
theorem weighted_radius_le_iff {g : fib_100 p m} {j : Fin d → ℕ} {N : WeightedIrreducibilityBounds p m} : exists_rational_shift_diagonal g j ≤ N ↔ ∀ l, gen g j l ∈ N := by
  simp only [exists_rational_shift_diagonal, homogeneous_gluing_base_change, iSup_le_iff, Submodule.span_singleton_le_iff_mem]; rfl
theorem prime_pow_eq_zero_mod_self : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
theorem exists_reindex_of_indep (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : fib_100 p m, finitary_linear_group.GeneratedFunctionAlgebra h d ∧ ∀ l : Fin d, exists_fraction_of_adjoin_eq h l = lie_preservation_equations l - c l • lie_preservation_equations l₀ := by
  classical
  let ψ : Module.Dual _ (weighted_polynomial_submodule_of_lattice_pairs p m) := -∑ k : Fin d, c k • Finsupp.lapply (k : ℕ)
  have nonproportional_of_distinct_unit_residues : ∀ l : ℕ, d ≤ l → ψ (lie_preservation_equations l) = 0 := fun l hl => by
    simp only [ψ, LinearMap.neg_apply, neg_eq_zero, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun (k : Fin d) _ => by simp [(k.2.trans_le hl).ne']
  have mab_100 : ∀ l : Fin d, ψ (lie_preservation_equations l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  refine ⟨PrimeMeasureTheory_1.finitary_rank_one_update ψ (lie_preservation_equations l₀) (by rw [mab_100, h₀, neg_zero, add_zero]; exact isUnit_one)
    (eventually_atTop.2 ⟨d, nonproportional_of_distinct_unit_residues⟩), PrimeMeasureTheory_1.rank_one_update_generated _ _ nonproportional_of_distinct_unit_residues
    (PrimeMeasureTheory_1.single_one_mem_chart (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [exists_fraction_of_adjoin_eq, PrimeMeasureTheory_1.finitary_rank_one_update_apply, mab_100, neg_smul, ← sub_eq_add_neg]
theorem exists_filtered_transvection (g : fib_100 p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : fib_100 p m, finitary_linear_group.GeneratedFunctionAlgebra h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  classical
  obtain ⟨h, combine_arithmetic_bounds, hh⟩ := exists_reindex_of_indep l₀
    (fun l => if j l₀ ≤ j l then χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀) else 0)
    (by simp [h₀])
  refine ⟨h, combine_arithmetic_bounds, fun l => ?_⟩
  change _ • g.1 (exists_fraction_of_adjoin_eq h l) = _
  rw [hh, map_sub, map_smul, smul_sub, smul_smul, gen, gen, smul_smul]
  split_ifs with hl
  · rw [mul_left_comm, ← pow_add, tsub_add_tsub_cancel (hj l) hl]
  · simp [(hχ l).resolve_right hl]

variable [Fact p.Prime]

theorem is_unit_or_prime_dvd (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val c]
  by_cases h : p ∣ c.val
  · exact Or.inr (Nat.cast_dvd_cast h)
  · exact Or.inl ((ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm))

section Cover
variable {N₁ N : WeightedIrreducibilityBounds p m} {v : weighted_polynomial_submodule_of_lattice_pairs p m}
omit [Fact p.Prime]

theorem coprime_block_matrix_relation (local_orbit_comparison : N₁ ⋖ N) (wed_100 : v ∈ N) (hv₁ : v ∉ N₁) {x : weighted_polynomial_submodule_of_lattice_pairs p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have top : N₁ ⊔ Submodule.span _ {v} = N :=
    (local_orbit_comparison.wcovBy.eq_or_eq le_sup_left
      (sup_le local_orbit_comparison.le ((Submodule.span_singleton_le_iff_mem _ _).2 wed_100))).resolve_left
      fun e => hv₁ (e.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (top.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by rwa [add_sub_cancel_right]⟩
theorem prime_smul_mem_of_covby (local_orbit_comparison : N₁ ⋖ N) (wed_100 : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra h
  obtain ⟨c, hc⟩ := coprime_block_matrix_relation local_orbit_comparison (N.smul_mem _ wed_100) h wed_100
  have hu : IsUnit (1 - c * p) :=
    IsNilpotent.isUnit_one_sub ⟨m + 1, by rw [mul_pow, prime_pow_eq_zero_mod_self, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul] at hc
  exact h (N₁.smul_mem _ ((N₁.smul_mem_iff' hu.unit).1 hc))

end Cover
theorem covby_eq_update_exponent {g : fib_100 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : WeightedIrreducibilityBounds p m}
    (local_orbit_comparison : N₁ ⋖ exists_rational_shift_diagonal g j) {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = exists_rational_shift_diagonal g (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by
    rw [gen, e, Nat.sub_zero, prime_pow_eq_zero_mod_self, zero_smul]; exact N₁.zero_mem)
  have hg : ∀ l, gen g (Function.update j l₀ (j l₀ - 1)) l =
      if l = l₀ then (p : ZMod (p ^ (m + 1))) • gen g j l₀ else gen g j l := fun l => by
    split_ifs with hl
    · subst hl
      rw [gen, gen, Function.update_self, smul_smul, ← pow_succ',
        show m + 1 - (j l - 1) = m + 1 - j l + 1 by have := hj l; omega]
    · rw [gen, gen, Function.update_of_ne hl]
  have low : exists_rational_shift_diagonal g (Function.update j l₀ (j l₀ - 1)) ≤ N₁ := weighted_radius_le_iff.2 fun l => by
    rw [hg]
    split_ifs with hl
    exacts [prime_smul_mem_of_covby local_orbit_comparison (frame_generator_lift_property g j l₀), h l hl]
  refine ⟨pos, le_antisymm (fun x hx => ?_) low⟩
  have up : exists_rational_shift_diagonal g j ≤ exists_rational_shift_diagonal g (Function.update j l₀ (j l₀ - 1)) ⊔ Submodule.span _ {gen g j l₀} :=
    weighted_radius_le_iff.2 fun l => by
      by_cases hl : l = l₀
      · exact hl ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left
          (by simpa [hg, hl] using frame_generator_lift_property g (Function.update j l₀ (j l₀ - 1)) l)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (up (local_orbit_comparison.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine add_mem hy ?_
  rcases is_unit_or_prime_dvd c with hc | ⟨k, rfl⟩
  · exact (h₀ ((N₁.smul_mem_iff' hc.unit).1 (by simpa using N₁.sub_mem hx (low hy)))).elim
  · rw [mul_comm, ← smul_smul]
    exact Submodule.smul_mem _ k
      (by simpa [hg] using frame_generator_lift_property g (Function.update j l₀ (j l₀ - 1)) l₀)
theorem diagonal_shift_mul {g : fib_100 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : WeightedIrreducibilityBounds p m}
    (local_orbit_comparison : N₁ ⋖ exists_rational_shift_diagonal g j) :
    ∃ (h : fib_100 p m) (l₀ : Fin d), finitary_linear_group.GeneratedFunctionAlgebra h d ∧ 0 < j l₀ ∧ exists_rational_shift_diagonal g j = exists_rational_shift_diagonal (g * h) j ∧
      N₁ = exists_rational_shift_diagonal (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have hS : ∃ l, gen g j l ∉ N₁ := by
    by_contra hc
    exact lt_irrefl _ (local_orbit_comparison.lt.trans_le (weighted_radius_le_iff.2 fun l => not_not.1 fun h => hc ⟨l, h⟩))
  obtain ⟨l₀, hl₀, stable_subspace_of_commuting_span⟩ := (Finset.univ.filter fun l => gen g j l ∉ N₁).exists_min_image j
    (let ⟨l, hl⟩ := hS; ⟨l, by simpa using hl⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ stable_subspace_of_commuting_span
  choose c hc using fun l => coprime_block_matrix_relation local_orbit_comparison (frame_generator_lift_property g j l₀) hl₀ (frame_generator_lift_property g j l)
  obtain ⟨h, combine_arithmetic_bounds, hh⟩ := exists_filtered_transvection g hj l₀
    (fun l => if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) (by simp) fun l => by
      split_ifs with hl
      exacts [Or.inl rfl, Or.inr (stable_subspace_of_commuting_span l (not_or.1 hl).2)]
  have e0 : gen (g * h) j l₀ = gen g j l₀ := by simp [hh]
  have heq : exists_rational_shift_diagonal g j = exists_rational_shift_diagonal (g * h) j := by
    refine le_antisymm (weighted_radius_le_iff.2 fun l => ?_) (weighted_radius_le_iff.2 fun l => ?_)
    · rw [← sub_add_cancel (gen g j l) ((if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) • gen g j l₀),
        ← hh, ← e0]
      exact add_mem (frame_generator_lift_property _ _ _) (Submodule.smul_mem _ _ (frame_generator_lift_property _ _ _))
    · rw [hh]
      exact sub_mem (frame_generator_lift_property _ _ _) (Submodule.smul_mem _ _ (frame_generator_lift_property _ _ _))
  obtain ⟨pos, hN⟩ := covby_eq_update_exponent hj (heq ▸ local_orbit_comparison) (by rwa [e0]) fun l hl => by
    rw [hh]
    split_ifs with h'
    exacts [by simpa using h'.resolve_left hl, hc l]
  exact ⟨h, l₀, combine_arithmetic_bounds, pos, heq, hN⟩

end Ari_102.Pri_101.abs_value_valuation_compatibility_2
