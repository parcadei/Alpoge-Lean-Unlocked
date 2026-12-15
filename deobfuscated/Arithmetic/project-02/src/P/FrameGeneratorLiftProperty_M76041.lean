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

theorem refl_trans_gen_cov_by_of_finite_interval {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite) (le : a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  have := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  have chain := le_iff_reflTransGen_covBy.1 (show (⟨a, le_rfl, le⟩ : Set.Icc a b) ≤ ⟨b, le, le_rfl⟩ from le)
  exact chain.lift Subtype.val fun _ _ h =>
    h.image (OrderEmbedding.subtype _) (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)

def gen (g : fib_100 p m) (j : Fin d → ℕ) (l : Fin d) : weighted_polynomial_submodule_of_lattice_pairs p m := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • exists_fraction_of_adjoin_eq g l

theorem frame_generator_lift_property (g : fib_100 p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ exists_rational_shift_diagonal g j :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_span_singleton_self _)

theorem weighted_radius_le_iff {g : fib_100 p m} {j : Fin d → ℕ} {N : WeightedIrreducibilityBounds p m} : exists_rational_shift_diagonal g j ≤ N ↔ ∀ l, gen g j l ∈ N :=
  iSup_le_iff.trans (forall_congr' fun _ => Submodule.span_singleton_le_iff_mem _ _)

theorem prime_pow_eq_zero_mod_self : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem exists_reindex_of_indep (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : fib_100 p m, finitary_linear_group.GeneratedFunctionAlgebra h d ∧ ∀ l : Fin d, exists_fraction_of_adjoin_eq h l = lie_preservation_equations l - c l • lie_preservation_equations l₀ := by
  let ψ : Module.Dual (ZMod (p ^ (m + 1))) (weighted_polynomial_submodule_of_lattice_pairs p m) := -∑ l : Fin d, c l • Finsupp.lapply (l : ℕ)
  have mab_100 : ∀ l : Fin d, ψ (lie_preservation_equations l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  have nonproportional_of_distinct_unit_residues : ∀ l, d ≤ l → ψ (lie_preservation_equations l) = 0 := fun l hl => by
    have ne : ∀ k : Fin d, l ≠ k := fun k => (k.2.trans_le hl).ne'
    simp [ψ, ne]
  have unit : IsUnit (1 + ψ (lie_preservation_equations l₀)) := by simp [mab_100, h₀]
  refine ⟨PrimeMeasureTheory_1.finitary_rank_one_update ψ (lie_preservation_equations l₀) unit (eventually_atTop.2 ⟨d, nonproportional_of_distinct_unit_residues⟩),
    PrimeMeasureTheory_1.rank_one_update_generated _ _ nonproportional_of_distinct_unit_residues (PrimeMeasureTheory_1.single_one_mem_chart (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [exists_fraction_of_adjoin_eq, PrimeMeasureTheory_1.finitary_rank_one_update_apply, mab_100, neg_smul, sub_eq_add_neg]

theorem exists_filtered_transvection (g : fib_100 p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : fib_100 p m, finitary_linear_group.GeneratedFunctionAlgebra h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  obtain ⟨h, combine_arithmetic_bounds, hfr⟩ := exists_reindex_of_indep l₀ (fun l => χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) (by simp [h₀])
  have exists_full_root_presentation : ∀ l : Fin d, exists_fraction_of_adjoin_eq (g * h) l = exists_fraction_of_adjoin_eq g l - (χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) • exists_fraction_of_adjoin_eq g l₀ :=
    fun l => by rw [show exists_fraction_of_adjoin_eq (g * h) l = g.1 (exists_fraction_of_adjoin_eq h l) from rfl, hfr, map_sub, map_smul]
  refine ⟨h, combine_arithmetic_bounds, fun l => ?_⟩
  rw [gen, exists_full_root_presentation, smul_sub, gen, gen, smul_smul, smul_smul]
  rcases hχ l with zero | le
  · simp [zero]
  · have := hj l
    rw [mul_left_comm, ← pow_add, show m + 1 - j l + (j l - j l₀) = m + 1 - j l₀ by omega]

variable [Fact p.Prime]

theorem is_unit_or_prime_dvd (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  by_cases h : p ∣ n
  · exact .inr (Nat.cast_dvd_cast h)
  · exact .inl ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.2 h).symm.pow_right _))

section Cover
variable {N₁ N : WeightedIrreducibilityBounds p m} {v : weighted_polynomial_submodule_of_lattice_pairs p m}
omit [Fact p.Prime]

theorem coprime_block_matrix_relation (local_orbit_comparison : N₁ ⋖ N) (wed_100 : v ∈ N) (hv₁ : v ∉ N₁) {x : weighted_polynomial_submodule_of_lattice_pairs p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have lt : N₁ < N₁ ⊔ .span _ {v} := left_lt_sup.2 fun h => hv₁ (h (Submodule.mem_span_singleton_self v))
  have eq := (local_orbit_comparison.eq_or_eq lt.le (sup_le local_orbit_comparison.le ((Submodule.span_singleton_le_iff_mem _ _).2 wed_100))).resolve_left lt.ne'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (eq.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using hy⟩

theorem prime_smul_mem_of_covby (local_orbit_comparison : N₁ ⋖ N) (wed_100 : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra hp
  obtain ⟨c, hc⟩ := coprime_block_matrix_relation local_orbit_comparison (N.smul_mem _ wed_100) hp wed_100
  have nil : IsNilpotent (c * (p : ZMod (p ^ (m + 1)))) :=
    ⟨m + 1, by rw [mul_pow, prime_pow_eq_zero_mod_self, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul,
    N₁.smul_mem_iff_of_isUnit nil.isUnit_one_sub] at hc
  exact hp (N₁.smul_mem _ hc)
end Cover

theorem covby_eq_update_exponent {g : fib_100 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : WeightedIrreducibilityBounds p m} (local_orbit_comparison : N₁ ⋖ exists_rational_shift_diagonal g j)
    {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = exists_rational_shift_diagonal g (Function.update j l₀ (j l₀ - 1)) := by
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by simp [gen, e, prime_pow_eq_zero_mod_self])
  set j' := Function.update j l₀ (j l₀ - 1)
  have sta_101 : ∀ l, l ≠ l₀ → gen g j' l = gen g j l := fun l hl => by simp [gen, j', hl]
  have lower : gen g j' l₀ = (p : ZMod (p ^ (m + 1))) • gen g j l₀ := by
    have := hj l₀
    rw [gen, gen, smul_smul, ← pow_succ', show j' l₀ = j l₀ - 1 by simp [j'],
      show m + 1 - (j l₀ - 1) = m + 1 - j l₀ + 1 by omega]
  have le : exists_rational_shift_diagonal g j' ≤ N₁ := weighted_radius_le_iff.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact lower ▸ prime_smul_mem_of_covby local_orbit_comparison (frame_generator_lift_property g j l)
    · exact (sta_101 l hl).symm ▸ h l hl
  have span : exists_rational_shift_diagonal g j ≤ exists_rational_shift_diagonal g j' ⊔ .span _ {gen g j l₀} := weighted_radius_le_iff.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (sta_101 l hl ▸ frame_generator_lift_property g j' l)
  refine ⟨pos, le_antisymm (fun x hx => ?_) le⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (span (local_orbit_comparison.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases is_unit_or_prime_dvd c with unit | ⟨c, rfl⟩
  · exact absurd ((N₁.smul_mem_iff_of_isUnit unit).1 ((N₁.add_mem_iff_right (le hy)).1 hx)) h₀
  · rw [mul_comm, mul_smul, ← lower]
    exact add_mem hy (Submodule.smul_mem _ _ (frame_generator_lift_property g j' l₀))

theorem diagonal_shift_mul {g : fib_100 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : WeightedIrreducibilityBounds p m} (local_orbit_comparison : N₁ ⋖ exists_rational_shift_diagonal g j) :
    ∃ (h : fib_100 p m) (l₀ : Fin d), finitary_linear_group.GeneratedFunctionAlgebra h d ∧ 0 < j l₀ ∧ exists_rational_shift_diagonal g j = exists_rational_shift_diagonal (g * h) j ∧
      N₁ = exists_rational_shift_diagonal (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have some : (Finset.univ.filter fun l => gen g j l ∉ N₁).Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt weighted_radius_le_iff.2 local_orbit_comparison.lt.not_ge)
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, h₀, least⟩ := Finset.exists_min_image _ j some
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ least
  have choice : ∀ l, ∃ c : ZMod (p ^ (m + 1)), (l = l₀ → c = 0) ∧ (c = 0 ∨ j l₀ ≤ j l) ∧
      (l ≠ l₀ → gen g j l - c • gen g j l₀ ∈ N₁) := fun l => by
    by_cases hl : l = l₀ ∨ gen g j l ∈ N₁
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => by simpa using hl.resolve_left ne⟩
    · obtain ⟨c, hc⟩ := coprime_block_matrix_relation local_orbit_comparison (frame_generator_lift_property g j l₀) h₀ (frame_generator_lift_property g j l)
      exact ⟨c, fun e => (hl (.inl e)).elim, .inr (least l fun e => hl (.inr e)), fun _ => hc⟩
  choose χ χ₀ h_arg_5969 h_arg_428 using choice
  obtain ⟨h, combine_arithmetic_bounds, hgen⟩ := exists_filtered_transvection g hj l₀ χ (χ₀ l₀ rfl) h_arg_5969
  have fixed : gen (g * h) j l₀ = gen g j l₀ := by simp [hgen, χ₀ l₀ rfl]
  have sta_101 : exists_rational_shift_diagonal g j = exists_rational_shift_diagonal (g * h) j := le_antisymm
    (weighted_radius_le_iff.2 fun l => by
      rw [← sub_add_cancel (gen g j l) (χ l • gen g j l₀), ← hgen, ← fixed]
      exact add_mem (frame_generator_lift_property _ j l) (Submodule.smul_mem _ _ (frame_generator_lift_property _ j l₀)))
    (weighted_radius_le_iff.2 fun l => hgen l ▸ sub_mem (frame_generator_lift_property g j l) (Submodule.smul_mem _ _ (frame_generator_lift_property g j l₀)))
  obtain ⟨pos, eq⟩ := covby_eq_update_exponent hj (sta_101 ▸ local_orbit_comparison) (fixed ▸ h₀) fun l hl => hgen l ▸ h_arg_428 l hl
  exact ⟨h, l₀, combine_arithmetic_bounds, pos, sta_101, eq⟩

end Ari_102.Pri_101.abs_value_valuation_compatibility_2
