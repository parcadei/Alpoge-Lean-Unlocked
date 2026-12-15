module

public import P.CompletionLimitOfLieRelations_M73641

@[expose] public section

open Filter Finsupp
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ}

abbrev exists_polynomial_lift_with_support (p m : ℕ) (r : ℕ → ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m := Finsupp.lmapDomain _ _ r

theorem reindex_basis_vector (r : ℕ → ℕ) (l : ℕ) : exists_polynomial_lift_with_support p m r (lie_preservation_equations l) = lie_preservation_equations (r l) :=
  Finsupp.mapDomain_single

theorem polynomial_lift_comp (r r' : ℕ → ℕ) : exists_polynomial_lift_with_support p m r ∘ₗ exists_polynomial_lift_with_support p m r' = exists_polynomial_lift_with_support p m (r ∘ r') :=
  (Finsupp.lmapDomain_comp _ _ r' r).symm

theorem polynomial_lift_comp_inverse {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) :
    exists_polynomial_lift_with_support p m r ∘ₗ exists_polynomial_lift_with_support p m r' = LinearMap.id := by
  rw [polynomial_lift_comp, show r ∘ r' = id from funext h]
  exact Finsupp.lmapDomain_id _ _

theorem map_le_weighted_bounds {B : WeightedIrreducibilityBounds p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ weighted_bounds_of_set p m S)
    (h : ∀ l ∈ S, r l ∈ T) : B.map (exists_polynomial_lift_with_support p m r) ≤ weighted_bounds_of_set p m T :=
  (Submodule.map_mono hB).trans (map_weighted_span_le fun l hl => by rw [reindex_basis_vector]; exact lie_equations_mem_weighted_bounds (h l hl))

theorem le_weighted_bounds_univ (B : WeightedIrreducibilityBounds p m) : B ≤ weighted_bounds_of_set p m Set.univ :=
  fun _ _ => mem_supported_iff.2 fun _ h => (h trivial).elim

theorem mem_weighted_bounds_inter_iff {S T : Set ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} :
    v ∈ weighted_bounds_of_set p m (S ∩ T) ↔ v ∈ weighted_bounds_of_set p m S ∧ v ∈ weighted_bounds_of_set p m T := by
  rw [weighted_bounds_of_set, Finsupp.supported_inter, Submodule.mem_inf]

private theorem weighted_bounds_of_intersection_subset {B : WeightedIrreducibilityBounds p m} {S T U : Set ℕ} (hS : B ≤ weighted_bounds_of_set p m S) (hT : B ≤ weighted_bounds_of_set p m T)
    (h : ∀ l, l ∈ S → l ∈ T → l ∈ U) : B ≤ weighted_bounds_of_set p m U :=
  fun _ wed_100 => supported_submodule_mono (fun l hl => h l hl.1 hl.2) (mem_weighted_bounds_inter_iff.2 ⟨hS wed_100, hT wed_100⟩)

def MonodromySubspaceConditions (f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (lie_preservation_equations l) ∈ weighted_bounds_of_set p m {l' | w' l' = w l}

theorem monodromy_subspace_of_lift {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : MonodromySubspaceConditions (exists_polynomial_lift_with_support p m r) w w' :=
  fun l => by rw [reindex_basis_vector]; exact lie_equations_mem_weighted_bounds (h l)

theorem MonodromySubspaceConditions.fg_adjoin_and_is_transcendence_basis {f g : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} {w w' : ℕ → ℤ} (hf : MonodromySubspaceConditions f w w')
    (hg : MonodromySubspaceConditions g w w') : MonodromySubspaceConditions (f - g) w w' :=
  fun l => by rw [LinearMap.sub_apply]; exact sub_mem (hf l) (hg l)

theorem MonodromySubspaceConditions.smul {f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} {w w' : ℕ → ℤ} (hf : MonodromySubspaceConditions f w w')
    (c : ZMod (p ^ (m + 1))) : MonodromySubspaceConditions (c • f) w w' :=
  fun l => by rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

namespace EquivariantPrimeFamily
variable (X) in
def SubmoduleExpr (w : ℕ → ℤ) (B : WeightedIrreducibilityBounds p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ weighted_bounds_of_set p m {l | k l = w l} → X.weighted_support_condition k B

namespace SubmoduleExpr
variable {w w' : ℕ → ℤ} {B B' : WeightedIrreducibilityBounds p m} {f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m}

theorem reindex_bounded_family {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ weighted_bounds_of_set p m {l | k l = w l}) (h : X.weighted_support_condition k B) :
    X.SubmoduleExpr w B :=
  ⟨hB, fun _ e' => h.congr hB <|
    weighted_bounds_of_intersection_subset e e' fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

private theorem le_weighted_bound_univ (k : ℕ →₀ ℤ) (B : WeightedIrreducibilityBounds p m) : B ≤ weighted_bounds_of_set p m {l | k l = k l} :=
  (le_weighted_bounds_univ B).trans (supported_submodule_mono fun _ _ => rfl)

theorem submodule_expr_of_weighted_support {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.weighted_support_condition k B) : X.SubmoduleExpr k B := reindex_bounded_family hB (le_weighted_bound_univ k B) h

theorem weighted_support_of_submodule_expr {k : ℕ →₀ ℤ} (h : X.SubmoduleExpr k B) : X.weighted_support_condition k B := h.2 k (le_weighted_bound_univ k B)

theorem congr (h : X.SubmoduleExpr w B) (e : B ≤ weighted_bounds_of_set p m {l | w l = w' l}) : X.SubmoduleExpr w' B :=
  ⟨h.1, fun _ e' => h.2 _ <|
    weighted_bounds_of_intersection_subset e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

theorem exists_homogeneous_substitution (hB : B.FG) {c : ℤ} (e : B ≤ weighted_bounds_of_set p m {l | w l = c}) : X.SubmoduleExpr w B :=
  ⟨hB, fun k e' => weighted_support_condition.weighted_support_of_integer_weight (.inl hB) <| integer_weight_of_coefficient_bounds (c := c) <|
    weighted_bounds_of_intersection_subset (U := {l | k l = c}) e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂⟩

theorem box_parametrization_bot : X.SubmoduleExpr w ⊥ := exists_homogeneous_substitution Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.SubmoduleExpr w B) (h' : X.SubmoduleExpr w' B) : X.SubmoduleExpr (w + w') B := by
  refine ⟨h.1, fun k prime_bound_of_valuation_reduction => ?_⟩
  obtain ⟨s, hs⟩ := fg_le_weighted_bounds_of_finset h.1
  obtain ⟨k₁, hk₁⟩ := small_range_convex_hull s w
  have h₂ := h'.2 (k - k₁) <| weighted_bounds_of_intersection_subset hs prime_bound_of_valuation_reduction fun l hl (e : k l = (w + w') l) => by
    simp [hk₁ l hl, e]
  simpa using (h.2 k₁ (hs.trans (supported_submodule_mono hk₁))).add h₂

theorem mat_100 (h : X.SubmoduleExpr w B) (T : Set ℕ) : X.SubmoduleExpr w (B ⊓ weighted_bounds_of_set p m T) := by
  classical
  refine ⟨fg_of_le_weighted_bounds h.1 inf_le_left, fun k prime_bound_of_valuation_reduction => ?_⟩
  obtain ⟨s, hs⟩ := fg_le_weighted_bounds_of_finset h.1
  obtain ⟨k₁, hk₁⟩ := small_range_convex_hull s w
  have hc := (h.2 k₁ (hs.trans (supported_submodule_mono hk₁))).mat_100 h.1 (s.filter (· ∉ T))
  have e : B ⊓ weighted_bounds_of_set p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ weighted_bounds_of_set p m T := by
    ext v
    simp only [Submodule.mem_inf, and_congr_right_iff, mem_supported_iff]
    refine fun wed_100 => ⟨fun H l hl => ?_, fun H l hl => H l fun hT => hl fun hF =>
      (Finset.mem_filter.1 hF).2 hT⟩
    by_cases hls : l ∈ s
    · exact H l fun hc => hc (Finset.mem_filter.2 ⟨hls, hl⟩)
    · exact mem_supported_iff.1 (hs wed_100) l hls
  rw [e] at hc
  exact hc.congr (fg_of_le_weighted_bounds h.1 inf_le_left) <| weighted_bounds_of_intersection_subset (inf_le_left.trans hs) prime_bound_of_valuation_reduction
    fun l hl (e : k l = w l) => (hk₁ l hl).trans e.symm

theorem submodule_expression_map (h : X.SubmoduleExpr w B) {s t : Finset ℕ} (hs : B ≤ weighted_bounds_of_set p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (lie_preservation_equations l) ∈ weighted_bounds_of_set p m (t ∩ {l' | w' l' = w l})) : X.SubmoduleExpr w' (B.map f) := by
  classical
  obtain ⟨k, hk⟩ := small_range_convex_hull (s ∪ t) fun l => if l ∈ s then w l else w' l
  have galois_compatibility_of_surjective_hom : ∀ l ∈ s, k l = w l := fun l hl => by simp [hk l (Finset.mem_union_left t hl), hl]
  have prime_condition_of_integral_matrix : ∀ l ∈ t, k l = w' l := fun l hl => by
    simp [hk l (Finset.mem_union_right s hl), Finset.disjoint_right.1 d hl]
  have hft : ∀ l ∈ s, f (lie_preservation_equations l) ∈ weighted_bounds_of_set p m t := fun l hl => supported_submodule_mono Set.inter_subset_left (hf l hl)
  refine reindex_bounded_family (h.1.map f) ((Submodule.map_mono hs).trans (map_weighted_span_le fun l hl =>
    supported_submodule_mono prime_condition_of_integral_matrix (hft l hl))) (weighted_support_condition.weighted_submodule_image_condition h.1 hs
    (fun l hl => supported_submodule_mono (Finset.disjoint_right.1 d) (hft l hl))
    (fun l hl => supported_submodule_mono (fun x (hx : x ∈ (↑t : Set ℕ) ∩ {l' | w' l' = w l}) =>
      show k x = k l from (prime_condition_of_integral_matrix x hx.1).trans ((hx.2 : w' x = w l).trans (galois_compatibility_of_surjective_hom l hl).symm)) (hf l hl))
    (h.2 k (hs.trans (supported_submodule_mono galois_compatibility_of_surjective_hom))))

theorem map (h : X.SubmoduleExpr w B) (hf : MonodromySubspaceConditions f w w') : X.SubmoduleExpr w' (B.map f) := by
  obtain ⟨s, hs⟩ := fg_le_weighted_bounds_of_finset h.1
  set T := s.biUnion fun l => (f (lie_preservation_equations l)).support
  set N := (s ∪ T).sup id + 1
  have lt : ∀ x ∈ s ∪ T, x < N := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  have h₁ := h.submodule_expression_map (f := exists_polynomial_lift_with_support p m (· + N)) (w' := fun l => w (l - N)) (t := s.image (· + N)) hs
    (Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      have := lt _ (Finset.mem_union_left T hx); omega)
    fun l hl => by
      rw [reindex_basis_vector]
      exact lie_equations_mem_weighted_bounds ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ := h₁.submodule_expression_map (f := f ∘ₗ exists_polynomial_lift_with_support p m (· - N)) (w' := w') (s := s.image (· + N)) (t := T)
    (map_le_weighted_bounds hs fun l hl => Finset.mem_image_of_mem _ hl)
    (Finset.disjoint_left.2 fun x hx h_loc_6446 => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have := lt _ (Finset.mem_union_right s h_loc_6446); omega)
    fun l hl => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl
      rw [LinearMap.comp_apply, reindex_basis_vector, Nat.add_sub_cancel]
      exact mem_weighted_bounds_inter_iff.2 ⟨(Finsupp.mem_supported _ _).2 fun x hx =>
        Finset.mem_biUnion.2 ⟨y, hy, hx⟩, hf y⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc,
    polynomial_lift_comp_inverse (r := (· - N)) (r' := (· + N)) fun l => Nat.add_sub_cancel l N,
    LinearMap.comp_id] at h₂

theorem ana_100 (h : X.SubmoduleExpr w B) (h' : X.SubmoduleExpr w B') : X.SubmoduleExpr w (B ⊔ B') := by
  have g₀ := h.map (monodromy_subspace_of_lift (r := (2 * ·)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have g₁ := h'.map (monodromy_subspace_of_lift (r := (2 * · + 1)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have d : Disjoint (B.map (exists_polynomial_lift_with_support p m (2 * ·))) (B'.map (exists_polynomial_lift_with_support p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported ((Set.disjoint_left (s := Set.range (2 * ·))
      (t := Set.range (2 * · + 1))).2 fun _ ⟨i, hi⟩ ⟨j, hj⟩ => by dsimp only at hi hj; omega)).mono
      (map_le_weighted_bounds (le_weighted_bounds_univ B) fun l _ => Set.mem_range_self l)
      (map_le_weighted_bounds (le_weighted_bounds_univ B') fun l _ => Set.mem_range_self l)
  have g : X.SubmoduleExpr (fun l => w (l / 2)) (B.map (exists_polynomial_lift_with_support p m (2 * ·)) ⊔ B'.map (exists_polynomial_lift_with_support p m (2 * · + 1))) :=
    ⟨g₀.1.sup g₁.1, fun k prime_bound_of_valuation_reduction => (g₀.2 k (le_sup_left.trans prime_bound_of_valuation_reduction)).ana_100 (.inl g₀.1) (.inl g₁.1) d
      (g₁.2 k (le_sup_right.trans prime_bound_of_valuation_reduction))⟩
  have := g.map (f := exists_polynomial_lift_with_support p m (· / 2)) (w' := w) (monodromy_subspace_of_lift fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp,
    polynomial_lift_comp_inverse (r := (· / 2)) (r' := (2 * ·)) fun _ => by omega,
    polynomial_lift_comp_inverse (r := (· / 2)) (r' := (2 * · + 1)) fun _ => by omega,
    Submodule.map_id, Submodule.map_id] at this

theorem weighted_bounds_submodule_expr (s : Finset ℕ) : X.SubmoduleExpr w (weighted_bounds_of_set p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [weighted_bounds_of_set] using (box_parametrization_bot : X.SubmoduleExpr w ⊥)
  | insert a s _ ih =>
    rw [weighted_bounds_of_set, Finset.coe_insert, Finsupp.supported_eq_span_single, Set.image_insert_eq,
      Submodule.span_insert, ← Finsupp.supported_eq_span_single]
    exact (exists_homogeneous_substitution (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (lie_equations_mem_weighted_bounds rfl))).ana_100 ih
end SubmoduleExpr
end EquivariantPrimeFamily
end Ari_102.Pri_101
