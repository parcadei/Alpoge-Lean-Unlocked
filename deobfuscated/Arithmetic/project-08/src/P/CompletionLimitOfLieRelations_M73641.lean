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

theorem mem_supported_iff {S : Set ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} : v ∈ weighted_bounds_of_set p m S ↔ ∀ l, l ∉ S → v l = 0 := Finsupp.mem_supported' _ _

theorem lie_equations_mem_weighted_bounds {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ weighted_bounds_of_set p m S :=
  Finsupp.single_mem_supported _ _ h

theorem supported_submodule_mono {S T : Set ℕ} (h : S ⊆ T) : weighted_bounds_of_set p m S ≤ weighted_bounds_of_set p m T := Finsupp.supported_mono h

theorem map_weighted_span_le {S : Set ℕ} {f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} {N : WeightedIrreducibilityBounds p m}
    (h : ∀ l ∈ S, f (lie_preservation_equations l) ∈ N) : (weighted_bounds_of_set p m S).map f ≤ N := by
  rw [weighted_bounds_of_set, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem submodule_map_congr {B : WeightedIrreducibilityBounds p m} {f g : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} (h : ∀ v ∈ B, f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)

theorem fg_le_weighted_bounds_of_finset {B : WeightedIrreducibilityBounds p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ weighted_bounds_of_set p m s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v wed_100 => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support wed_100))

theorem small_range_convex_hull (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def completion_limit_of_lie_relations (S : Set ℕ) [DecidablePred (· ∈ S)] : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem completion_limit_apply (S : Set ℕ) [DecidablePred (· ∈ S)] (v : weighted_polynomial_submodule_of_lattice_pairs p m) (l : ℕ) :
    completion_limit_of_lie_relations S v l = if l ∈ S then v l else 0 := rfl

theorem completion_limit_eq_self {S : Set ℕ} [DecidablePred (· ∈ S)] {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : v ∈ weighted_bounds_of_set p m S) : completion_limit_of_lie_relations S v = v := by
  ext l
  rw [completion_limit_apply]
  split_ifs with hl
  · rfl
  · exact (mem_supported_iff.1 h l hl).symm

theorem limit_eq_zero_of_complement {S : Set ℕ} [DecidablePred (· ∈ S)] {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : v ∈ weighted_bounds_of_set p m Sᶜ) : completion_limit_of_lie_relations S v = 0 := by
  ext l
  rw [completion_limit_apply]
  split_ifs with hl
  · exact mem_supported_iff.1 h l (not_not.2 hl)
  · rfl

theorem projection_apply_eq_ite (a : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (l : ℕ) : proj_comp_smul_add a v l = if l = a then 0 else v l := by
  by_cases h : l = a <;> simp [proj_comp_smul_add, h]

def exists_right_inverse_in_group (φ : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m) (h2 : ∀ v, φ (φ v) = 0) (h0 : ∀ᶠ l in atTop, φ (lie_preservation_equations l) = 0) :
    fib_100 p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change lie_preservation_equations l + φ (lie_preservation_equations l) = lie_preservation_equations l
      rw [hl, add_zero]⟩

theorem square_zero_preserves_fiber_exponent {φ : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (lie_preservation_equations l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (lie_preservation_equations l) ∈ weighted_bounds_of_coefficients p m k (k l)) :
    fiber_exponent_relation (exists_right_inverse_in_group φ h2 h0) k k := by
  intro c
  have hφ : ∀ v ∈ weighted_bounds_of_coefficients p m k c, φ v ∈ weighted_bounds_of_coefficients p m k c := fun v wed_100 =>
    map_weighted_span_le (S := {l | k l = c}) (fun l (hl : k l = c) => hl ▸ hk l) ⟨v, wed_100, rfl⟩
  refine le_antisymm ?_ fun v wed_100 => ⟨v - φ v, sub_mem wed_100 (hφ v wed_100), ?_⟩
  · rintro _ ⟨v, wed_100, rfl⟩
    exact add_mem wed_100 (hφ v wed_100)
  · exact (exists_right_inverse_in_group φ h2 h0).1.apply_symm_apply v

variable [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

theorem fg_of_le_weighted_bounds {N N' : WeightedIrreducibilityBounds p m} (h : N'.FG) (le : N ≤ N') : N.FG := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.of_le le

namespace EquivariantPrimeFamily
namespace weighted_support_condition
variable {k k' : ℕ →₀ ℤ} {B : WeightedIrreducibilityBounds p m}

theorem congr (hB : B.FG) (e : B ≤ weighted_bounds_of_set p m {l | k l = k' l}) (h : X.weighted_support_condition k B) : X.weighted_support_condition k' B := by
  have h0 : X.weighted_support_condition (k' - k) B := weighted_support_of_integer_weight (.inl hB) <| integer_weight_of_coefficient_bounds (c := 0) <|
    e.trans <| supported_submodule_mono fun l (hl : k l = k' l) => show (k' - k) l = 0 by simp [hl]
  simpa using h.add h0

theorem map_coefficients_of_algebra_compatibility (hB : B.FG) (h : X.weighted_support_condition k B) (s : Finset ℕ) : X.weighted_support_condition k (B.map (completion_limit_of_lie_relations (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (completion_limit_of_lie_relations (↑(∅ : Finset ℕ))ᶜ : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[_] _) = LinearMap.id := by
      ext1 v; ext1; ext l; simp [completion_limit_apply]
    rwa [this, Submodule.map_id]
  | insert a s _ ih =>
    have e : (completion_limit_of_lie_relations (↑(insert a s))ᶜ : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[_] _) = proj_comp_smul_add a ∘ₗ completion_limit_of_lie_relations (↑s)ᶜ := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl : l = a <;> simp [completion_limit_apply, projection_apply_eq_ite, hl]
    rw [e, Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine mem_supported_iff.2 fun l hl => ?_
    by_cases hla : l = a
    · simp [projection_apply_eq_ite, hla]
    · exact absurd (Finsupp.erase_ne hla) hl

theorem mat_100 (hB : B.FG) (h : X.weighted_support_condition k B) (s : Finset ℕ) : X.weighted_support_condition k (B ⊓ weighted_bounds_of_set p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa [weighted_bounds_of_set] using h
  | insert a s _ ih =>
    have e : B ⊓ weighted_bounds_of_set p m (↑(insert a s))ᶜ = B ⊓ weighted_bounds_of_set p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, mem_supported_iff, mem_hyp_one_iff_1, Set.mem_compl_iff, not_not, Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.log_quadratic_bound (fg_of_le_weighted_bounds hB inf_le_left) a).congr (fg_of_le_weighted_bounds hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, wed_100⟩
    refine mem_supported_iff.2 fun l hl => ?_
    by_cases hla : l = a
    · exact hla ▸ mem_hyp_one_iff_1.1 wed_100
    · exact absurd (Finsupp.erase_ne hla) hl

theorem weighted_submodule_image_condition (hB : B.FG) {s : Finset ℕ} (hs : B ≤ weighted_bounds_of_set p m s) {f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m}
    (hf : ∀ l ∈ s, f (lie_preservation_equations l) ∈ weighted_bounds_of_set p m (↑s)ᶜ) (hk : ∀ l ∈ s, f (lie_preservation_equations l) ∈ weighted_bounds_of_coefficients p m k (k l)) (h : X.weighted_support_condition k B) :
    X.weighted_support_condition k (B.map f) := by
  set φ : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m := f ∘ₗ completion_limit_of_lie_relations (↑s) with hφ
  have off : ∀ l, l ∉ s → φ (lie_preservation_equations l) = 0 := fun l hl => by
    rw [hφ, LinearMap.comp_apply, limit_eq_zero_of_complement (lie_equations_mem_weighted_bounds hl), map_zero]
  have on : ∀ v ∈ weighted_bounds_of_set p m s, φ v = f v := fun v wed_100 => by rw [hφ, LinearMap.comp_apply, completion_limit_eq_self wed_100]
  have im : ∀ v, φ v ∈ weighted_bounds_of_set p m (↑s)ᶜ := fun v =>
    map_weighted_span_le hf ⟨completion_limit_of_lie_relations (↑s) v, mem_supported_iff.2 fun l hl => by rw [completion_limit_apply, ite_eq_right hl], rfl⟩
  have h2 : ∀ v, φ (φ v) = 0 := fun v => by
    rw [hφ, LinearMap.comp_apply, limit_eq_zero_of_complement (im v), map_zero]
  have h0 : ∀ᶠ l in atTop, φ (lie_preservation_equations l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f := id) hs).not_gt hl
  have hk' : ∀ l, φ (lie_preservation_equations l) ∈ weighted_bounds_of_coefficients p m k (k l) := fun l => by
    by_cases hl : l ∈ s
    · exact on _ (lie_equations_mem_weighted_bounds hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key : X.weighted_support_condition k ((B.map (LinearMap.id + φ)).map (completion_limit_of_lie_relations (↑s)ᶜ)) :=
    (h.map (square_zero_preserves_fiber_exponent h2 h0 hk') (.inl hB)).map_coefficients_of_algebra_compatibility (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine submodule_map_congr (fun v wed_100 => ?_) ▸ key
  change completion_limit_of_lie_relations (↑s)ᶜ (v + φ v) = f v
  rw [map_add, completion_limit_eq_self (im v), limit_eq_zero_of_complement (by simpa using hs wed_100), zero_add, on v (hs wed_100)]
end weighted_support_condition
end EquivariantPrimeFamily
end Ari_102.Pri_101
