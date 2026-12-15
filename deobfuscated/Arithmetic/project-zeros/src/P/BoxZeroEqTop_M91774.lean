module
public import P.WeightedIrreducibilityBounds_M30832

@[expose] public section
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101.PrimeResidue_1
open PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime]

private theorem prod_vars_is_homogeneous : p.Prime := Fact.out

theorem generator_pow_prime_pow_eq_zero {e : ℕ} (h : m + 1 ≤ e) : (p : ZMod (p ^ (m + 1))) ^ e = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

theorem prime_pow_dvd_iff_zero {c : ZMod (p ^ (m + 1))} :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1) ∣ c ↔ c = 0 := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun hc => hc ▸ dvd_zero _⟩
  rw [hk, generator_pow_prime_pow_eq_zero le_rfl, zero_mul]

theorem pow_dvd_cast_iff {a : ℕ} (h : a ≤ m + 1) (v : ℕ) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (v : ZMod (p ^ (m + 1))) ↔ p ^ a ∣ v := by
  refine ⟨fun ⟨k, hk⟩ => ?_,
    fun wed_100 => by simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) wed_100⟩
  have e : ((v : ℕ) : ZMod (p ^ (m + 1))) = ((p ^ a * k.val : ℕ) : ZMod (p ^ (m + 1))) := by
    rw [hk, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [ZMod.natCast_eq_natCast_iff] at e
  exact Nat.modEq_zero_iff_dvd.1
    ((e.of_dvd (pow_dvd_pow p h)).trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)))

theorem prime_pow_dvd_mul_iff {a : ℕ} (h : a ≤ m + 1) (b : ℕ) (c : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (p : ZMod (p ^ (m + 1))) ^ b * c ↔
      (p : ZMod (p ^ (m + 1))) ^ (a - b) ∣ c := by
  rcases le_or_gt a b with hab | hab
  · rw [Nat.sub_eq_zero_of_le hab, pow_zero]
    exact ⟨fun _ => one_dvd _, fun _ => (pow_dvd_pow _ hab).mul_right c⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  rw [← ZMod.natCast_zmod_val c, ← Nat.cast_pow p b, ← Nat.cast_mul, pow_dvd_cast_iff h,
    pow_dvd_cast_iff (by omega), show b + k + 1 - b = k + 1 by omega,
    add_assoc, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos prod_vars_is_homogeneous.pos b)]

theorem prime_pow_ne_zero_mod_succ {e : ℕ} (h : e ≤ m) : (p : ZMod (p ^ (m + 1))) ^ e ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right prod_vars_is_homogeneous.one_lt]
  omega

theorem one_ne_zero' : (1 : ZMod (p ^ (m + 1))) ≠ 0 := by
  simpa using prime_pow_ne_zero_mod_succ (p := p) (Nat.zero_le m)

theorem reduction_eq_zero_iff_prime_dvd {c : ZMod (p ^ (m + 1))} :
    admissible_ray_of_local_bounds p 0 c = 0 ↔ (p : ZMod (p ^ (m + 1))) ∣ c := by
  rw [admissible_ray_of_local_bounds, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  simpa using (pow_dvd_cast_iff (p := p) (m := m) (a := 1) (by omega) c.val).symm

theorem add_order_prime_power {i : ℕ} (hi : i ≤ m + 1) :
    addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) = p ^ i := by
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_ne_zero _ prod_vars_is_homogeneous.ne_zero),
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le _ _)), Nat.pow_div (Nat.sub_le _ _) prod_vars_is_homogeneous.pos,
    Nat.sub_sub_self hi]

def box (g : fib_100 p m) (e : ℕ → ℕ) : WeightedIrreducibilityBounds p m where
  carrier := {a | ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l}
  add_mem' ha hb l := by
    rw [map_add, Finsupp.add_apply]
    exact dvd_add (ha l) (hb l)
  zero_mem' l := by simp
  smul_mem' c a ha l := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (ha l).mul_left c

variable {g : fib_100 p m} {e e' : ℕ → ℕ} {N : WeightedIrreducibilityBounds p m}

theorem mem_box_of_weight_gap {a : weighted_polynomial_submodule_of_lattice_pairs p m} :
    a ∈ box g e ↔ ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l :=
  Iff.rfl

theorem smul_generator_mem_box {c : ZMod (p ^ (m + 1))} {l : ℕ} (h : (p : ZMod (p ^ (m + 1))) ^ e l ∣ c) :
    c • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l ∈ box g e := fun k => by
  rw [map_smul, LinearEquiv.symm_apply_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hk : k = l
  · subst hk
    simpa using h
  · simp [Ne.symm hk]

theorem eq_sum_smul_basis (g : fib_100 p m) (a : weighted_polynomial_submodule_of_lattice_pairs p m) :
    a = ∑ l ∈ (g.1.symm a).support, g.1.symm a l • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l := by
  conv_lhs => rw [← g.1.apply_symm_apply a, ← (g.1.symm a).sum_single]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [← Finsupp.smul_single_one, map_smul]

theorem box_mono (h : ∀ l, e l ≤ m → (p : ZMod (p ^ (m + 1))) ^ e l • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l ∈ N) :
    box g e ≤ N := fun a ha => by
  rw [eq_sum_smul_basis g a]
  refine N.sum_mem fun l _ => ?_
  obtain ⟨k, hk⟩ := mem_box_of_weight_gap.1 ha l
  rw [hk]
  by_cases hl : e l ≤ m
  · rw [mul_comm, mul_smul]
    exact N.smul_mem k (h l hl)
  · rw [generator_pow_prime_pow_eq_zero (by omega), zero_mul, zero_smul]
    exact N.zero_mem

theorem box_antitone (h : ∀ l, e' l ≤ e l) : box g e ≤ box g e' := fun _ ha =>
  mem_box_of_weight_gap.2 fun l => (pow_dvd_pow _ (h l)).trans (mem_box_of_weight_gap.1 ha l)

theorem box_sup_box : box g e ⊔ box g e' = box g fun l => min (e l) (e' l) := by
  refine le_antisymm
    (sup_le (box_antitone fun l => min_le_left _ _) (box_antitone fun l => min_le_right _ _))
    (box_mono fun l _ => ?_)
  rcases le_total (e l) (e' l) with hl | hl
  · rw [min_eq_left hl]
    exact Submodule.mem_sup_left (smul_generator_mem_box dvd_rfl)
  · rw [min_eq_right hl]
    exact Submodule.mem_sup_right (smul_generator_mem_box dvd_rfl)

theorem box_inf : box g e ⊓ box g e' = box g fun l => max (e l) (e' l) := by
  refine le_antisymm (fun a ha l => ?_)
    (le_inf (box_antitone fun l => le_max_left _ _) (box_antitone fun l => le_max_right _ _))
  dsimp only
  rcases le_total (e l) (e' l) with hl | hl
  · rw [max_eq_right hl]
    exact mem_box_of_weight_gap.1 (Submodule.mem_inf.1 ha).2 l
  · rw [max_eq_left hl]
    exact mem_box_of_weight_gap.1 (Submodule.mem_inf.1 ha).1 l

theorem box_zero_eq_top (g : fib_100 p m) : box g (fun _ => 0) = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_box_of_weight_gap.2 fun _ => by simp

theorem box_succ_eq_bot (g : fib_100 p m) : box g (fun _ => m + 1) = ⊥ := by
  refine eq_bot_iff.2 fun a ha => (Submodule.mem_bot _).2 ?_
  have h0 : g.1.symm a = 0 := Finsupp.ext fun l => prime_pow_dvd_iff_zero.1 (mem_box_of_weight_gap.1 ha l)
  simpa using congrArg g.1 h0

open Classical in
theorem box_eq_zero_on_subset (g : fib_100 p m) (S : Set ℕ) :
    (.span _ (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g '' S) : WeightedIrreducibilityBounds p m) = box g fun l => if l ∈ S then 0 else m + 1 := by
  refine le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2 fun l hl => ?_))
    (box_mono fun l hl => ?_)
  · have := smul_generator_mem_box (g := g) (e := fun l => if l ∈ S then 0 else m + 1) (c := 1) (l := l)
      (by simp [hl])
    rwa [one_smul] at this
  · by_cases hS : l ∈ S
    · simp only [hS, ite_true, pow_zero, one_smul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ hS)
    · simp [hS] at hl

theorem is_compl_span_image_compl (g : fib_100 p m) (S : Set ℕ) :
    IsCompl (.span _ (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g '' S) : WeightedIrreducibilityBounds p m) (.span _ (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g '' Sᶜ)) := by
  rw [box_eq_zero_on_subset, box_eq_zero_on_subset, isCompl_iff, disjoint_iff, codisjoint_iff, box_inf, box_sup_box,
    ← box_succ_eq_bot g, ← box_zero_eq_top g]
  constructor <;> congr 1 <;> funext l <;> by_cases h : l ∈ S <;> simp [h]

theorem box_eq_truncated_box (g : fib_100 p m) (d : ℕ) : nonproportional_of_distinct_unit_residues g d = box g fun l => if l < d then m + 1 else 0 := by
  rw [nonproportional_of_distinct_unit_residues, box_eq_zero_on_subset]
  congr 1
  funext l
  simp only [Set.mem_Ici]
  split_ifs <;> omega

theorem box_eq_complement_indices (g : fib_100 p m) {d : ℕ} (j : Fin d → ℕ) :
    exists_rational_shift_diagonal g j = box g fun l => if h : l < d then m + 1 - j ⟨l, h⟩ else m + 1 := by
  rw [exists_rational_shift_diagonal]
  refine le_antisymm (iSup_le fun l => (Submodule.span_singleton_le_iff_mem _ _).2
    (smul_generator_mem_box (by simp [l.2]))) (box_mono fun l hl => ?_)
  by_cases h : l < d
  · simp only [h, dite_true]
    exact Submodule.mem_iSup_of_mem ⟨l, h⟩ (Submodule.mem_span_singleton_self _)
  · simp [h] at hl

theorem full_box_eq_span (g : fib_100 p m) (d : ℕ) :
    (exists_rational_shift_diagonal g fun _ : Fin d => m + 1) = .span _ (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g '' Set.Iio d) := by
  rw [box_eq_complement_indices, box_eq_zero_on_subset]
  congr 1
  funext l
  by_cases h : l < d <;> simp [h]

theorem extend_algebraically_independent_coordinates (s : ZMod (p ^ (m + 1))) :
    ∃ t : fib_100 p m, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq t 0 = lie_preservation_equations 0 + s • lie_preservation_equations 1 ∧ ∀ l, l ≠ 0 → PrimeLocalAnalysis.exists_fraction_of_adjoin_eq t l = lie_preservation_equations l := by
  let u : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m := (Finsupp.lapply 0).smulRight (s • lie_preservation_equations 1)
  let f := LinearMap.id + u
  let f' := LinearMap.id - u
  have h1 : f ∘ₗ f' = LinearMap.id := LinearMap.ext fun x => by simp [f, f', u]
  have h2 : f' ∘ₗ f = LinearMap.id := LinearMap.ext fun x => by simp [f, f', u]
  let E : weighted_polynomial_submodule_of_lattice_pairs p m ≃ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m :=
    { f with invFun := f', left_inv := LinearMap.congr_fun h2, right_inv := LinearMap.congr_fun h1 }
  have hE : ∀ l, E (lie_preservation_equations l) = lie_preservation_equations l + if l = 0 then s • lie_preservation_equations 1 else 0 := fun l => by
    by_cases h : l = 0 <;> simp [E, f, u, h]
  refine ⟨⟨E, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩, by simpa using hE 0,
    fun l hl => by simpa [hl] using hE l⟩
  simpa [show n ≠ 0 by omega] using hE n

end Ari_102.Pri_101.PrimeResidue_1
