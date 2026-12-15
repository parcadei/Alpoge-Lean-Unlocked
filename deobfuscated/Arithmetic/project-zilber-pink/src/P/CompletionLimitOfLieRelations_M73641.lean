module

public import P.TendstoOfFlatValuationTransfer_M24690
public import P.IsAlgebraicOfPolynomialRelation_M18057

@[expose] public section

open Filter Finsupp
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ}

abbrev weighted_bounds_of_set (p m : ℕ) (S : Set ℕ) : WeightedIrreducibilityBounds p m := Finsupp.supported _ _ S

theorem mem_supported_iff {S : Set ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} : v ∈ weighted_bounds_of_set p m S ↔ ∀ l, l ∉ S → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem lie_equations_mem_weighted_bounds {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ weighted_bounds_of_set p m S :=
  Finsupp.single_mem_supported _ _ h

theorem supported_submodule_mono {S T : Set ℕ} (h : S ⊆ T) : weighted_bounds_of_set p m S ≤ weighted_bounds_of_set p m T :=
  Finsupp.supported_mono h

theorem map_weighted_span_le {S : Set ℕ} {f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} {N : WeightedIrreducibilityBounds p m}
    (h : ∀ l ∈ S, f (lie_preservation_equations l) ∈ N) : (weighted_bounds_of_set p m S).map f ≤ N := by
  rw [weighted_bounds_of_set, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  exact fun _ ⟨l, hl, e⟩ => e ▸ h l hl

theorem submodule_map_congr {B : WeightedIrreducibilityBounds p m} {f g : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m}
    (h : ∀ v ∈ B, f v = g v) : B.map f = B.map g := by
  ext
  exact exists_congr fun y => and_congr_right fun hy => by rw [h y hy]

theorem fg_le_weighted_bounds_of_finset {B : WeightedIrreducibilityBounds p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ weighted_bounds_of_set p m s := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v wed_100 => mem_supported_iff.2 fun l hl =>
    Finsupp.notMem_support_iff.1 fun h' => hl (Finset.mem_biUnion.2 ⟨v, wed_100, h'⟩)⟩

theorem small_range_convex_hull (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def completion_limit_of_lie_relations (S : Set ℕ) [DecidablePred (· ∈ S)] : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem completion_limit_apply (S : Set ℕ) [DecidablePred (· ∈ S)] (v : weighted_polynomial_submodule_of_lattice_pairs p m) (l : ℕ) :
    completion_limit_of_lie_relations S v l = if l ∈ S then v l else 0 := rfl

theorem completion_limit_eq_self {S : Set ℕ} [DecidablePred (· ∈ S)] {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : v ∈ weighted_bounds_of_set p m S) :
    completion_limit_of_lie_relations S v = v := by
  ext l
  rw [completion_limit_apply]
  split_ifs with hl
  exacts [rfl, (mem_supported_iff.1 h l hl).symm]

theorem limit_eq_zero_of_complement {S : Set ℕ} [DecidablePred (· ∈ S)] {v : weighted_polynomial_submodule_of_lattice_pairs p m}
    (h : v ∈ weighted_bounds_of_set p m Sᶜ) : completion_limit_of_lie_relations S v = 0 := by
  ext l
  rw [completion_limit_apply]
  split_ifs with hl
  exacts [mem_supported_iff.1 h l (not_not.2 hl), rfl]

theorem projection_apply_eq_ite (a : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (l : ℕ) : proj_comp_smul_add a v l = if l = a then 0 else v l := by
  rcases eq_or_ne l a with rfl | h
  · simp [proj_comp_smul_add]
  · simp [proj_comp_smul_add, Finsupp.single_apply, h, h.symm]

def exists_right_inverse_in_group (φ : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m) (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (lie_preservation_equations l) = 0) : fib_100 p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change lie_preservation_equations l + φ (lie_preservation_equations l) = lie_preservation_equations l
      rw [hl, add_zero]⟩

theorem square_zero_preserves_fiber_exponent {φ : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (lie_preservation_equations l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (lie_preservation_equations l) ∈ weighted_bounds_of_coefficients p m k (k l)) :
    fiber_exponent_relation (exists_right_inverse_in_group φ h2 h0) k k := fun c => by
  have hN : ∀ v ∈ weighted_bounds_of_coefficients p m k c, φ v ∈ weighted_bounds_of_coefficients p m k c := fun v wed_100 =>
    map_weighted_span_le (S := {l | k l = c}) (fun l hl => hl ▸ hk l) (Submodule.mem_map_of_mem wed_100)
  refine map_eq_of_mem_iff fun v => ⟨fun h => ?_, fun h => add_mem h (hN v h)⟩
  change v + φ v ∈ _ at h
  simpa [h2] using sub_mem h (hN _ h)

variable [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

theorem fg_of_le_weighted_bounds {N N' : WeightedIrreducibilityBounds p m} (h : N'.FG) (le : N ≤ N') : N.FG :=
  Submodule.FG.of_le h le

namespace EquivariantPrimeFamily
namespace weighted_support_condition
variable {k k' : ℕ →₀ ℤ} {B : WeightedIrreducibilityBounds p m}

theorem congr (hB : B.FG) (e : B ≤ weighted_bounds_of_set p m {l | k l = k' l}) (h : X.weighted_support_condition k B) :
    X.weighted_support_condition k' B := by
  simpa using h.add (weighted_support_of_integer_weight (.inl hB) (integer_weight_of_coefficient_bounds (c := 0) fun v wed_100 =>
    mem_weight_space_iff_support.2 fun l hl => mem_supported_iff.1 (e wed_100) l fun h' => hl (by simp [show k l = k' l from h']))
    : X.weighted_support_condition (k' - k) B)

theorem map_coefficients_of_algebra_compatibility (hB : B.FG) (h : X.weighted_support_condition k B) (s : Finset ℕ) : X.weighted_support_condition k (B.map (completion_limit_of_lie_relations (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    convert h using 1
    rw [submodule_map_congr (g := LinearMap.id) fun v _ => by ext l; simp [completion_limit_apply], Submodule.map_id]
  | insert a s ha ih =>
    convert (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_ using 1
    · rw [← Submodule.map_comp]
      refine submodule_map_congr fun v _ => ?_
      ext l
      by_cases hl : l = a <;> by_cases hs : l ∈ s <;> simp [completion_limit_apply, projection_apply_eq_ite, hl, hs]
    · rintro _ ⟨v, -, rfl⟩
      refine mem_supported_iff.2 fun l hl => ?_
      obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
      simp [projection_apply_eq_ite]

theorem mat_100 (hB : B.FG) (h : X.weighted_support_condition k B) (s : Finset ℕ) : X.weighted_support_condition k (B ⊓ weighted_bounds_of_set p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    have e : B ⊓ weighted_bounds_of_set p m (↑(insert a s))ᶜ = B ⊓ weighted_bounds_of_set p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, mem_supported_iff, mem_hyp_one_iff_1, Set.mem_compl_iff, not_not,
        Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
      exact ⟨fun ⟨wed_100, h⟩ => ⟨⟨wed_100, fun l hl => h l (.inr hl)⟩, h a (.inl rfl)⟩,
        fun ⟨⟨wed_100, h⟩, ha⟩ => ⟨wed_100, fun l hl => hl.elim (· ▸ ha) (h l)⟩⟩
    rw [e]
    refine (ih.log_quadratic_bound (fg_of_le_weighted_bounds hB inf_le_left) a).congr
      (fg_of_le_weighted_bounds hB (inf_le_left.trans inf_le_left)) fun v wed_100 => mem_supported_iff.2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
    exact mem_hyp_one_iff_1.1 wed_100.2

theorem weighted_submodule_image_condition (hB : B.FG) {s : Finset ℕ} (hs : B ≤ weighted_bounds_of_set p m s)
    {f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} (hf : ∀ l ∈ s, f (lie_preservation_equations l) ∈ weighted_bounds_of_set p m (↑s)ᶜ)
    (hk : ∀ l ∈ s, f (lie_preservation_equations l) ∈ weighted_bounds_of_coefficients p m k (k l)) (h : X.weighted_support_condition k B) : X.weighted_support_condition k (B.map f) := by
  have fs : ∀ {w : weighted_polynomial_submodule_of_lattice_pairs p m}, w ∈ weighted_bounds_of_set p m s → f w ∈ weighted_bounds_of_set p m (↑s)ᶜ := fun hw =>
    map_weighted_span_le hf (Submodule.mem_map_of_mem hw)
  have translated_coordinate_estimate : ∀ w : weighted_polynomial_submodule_of_lattice_pairs p m, completion_limit_of_lie_relations (↑s) w ∈ weighted_bounds_of_set p m s := fun w =>
    mem_supported_iff.2 fun _ hl => if_neg hl
  have h2 : ∀ v, (f ∘ₗ completion_limit_of_lie_relations (↑s)) ((f ∘ₗ completion_limit_of_lie_relations (↑s)) v) = 0 := fun v => by
    simp only [LinearMap.comp_apply]
    rw [limit_eq_zero_of_complement (fs (translated_coordinate_estimate v)), map_zero]
  have h0 : ∀ᶠ l in atTop, (f ∘ₗ completion_limit_of_lie_relations (↑s)) (lie_preservation_equations l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => by
      rw [LinearMap.comp_apply, limit_eq_zero_of_complement (lie_equations_mem_weighted_bounds (S := (↑s)ᶜ)
        fun h => (Finset.le_sup (f := id) h).not_gt hl), map_zero]
  have hg : fiber_exponent_relation (exists_right_inverse_in_group _ h2 h0) k k := square_zero_preserves_fiber_exponent h2 h0 fun l => by
    by_cases hl : l ∈ s
    · rw [LinearMap.comp_apply, completion_limit_eq_self (lie_equations_mem_weighted_bounds (S := ↑s) hl)]
      exact hk l hl
    · rw [LinearMap.comp_apply, limit_eq_zero_of_complement (lie_equations_mem_weighted_bounds (S := (↑s)ᶜ) hl), map_zero]
      exact zero_mem _
  convert (h.map hg (.inl hB)).map_coefficients_of_algebra_compatibility (hB.map _) s using 1
  rw [← Submodule.map_comp]
  refine submodule_map_congr fun v wed_100 => ?_
  have hv' := hs wed_100
  change f v = completion_limit_of_lie_relations (↑s)ᶜ (v + (f ∘ₗ completion_limit_of_lie_relations ↑s) v)
  rw [LinearMap.comp_apply, completion_limit_eq_self hv', map_add,
    limit_eq_zero_of_complement (by rwa [compl_compl]), zero_add, completion_limit_eq_self (fs hv')]
end weighted_support_condition
end EquivariantPrimeFamily
end Ari_102.Pri_101
