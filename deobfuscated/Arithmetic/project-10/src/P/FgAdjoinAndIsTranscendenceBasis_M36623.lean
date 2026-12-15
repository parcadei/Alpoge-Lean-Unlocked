module

public import P.CompletionLimitOfLieRelations_M73641

@[expose] public section

open Filter Finsupp
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ}

abbrev exists_polynomial_lift_with_support (p m : ℕ) (r : ℕ → ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m := Finsupp.lmapDomain _ _ r

theorem reindex_basis_vector (r : ℕ → ℕ) (l : ℕ) : exists_polynomial_lift_with_support p m r (lie_preservation_equations l) = lie_preservation_equations (r l) := Finsupp.mapDomain_single

theorem polynomial_lift_comp (r r' : ℕ → ℕ) : exists_polynomial_lift_with_support p m r ∘ₗ exists_polynomial_lift_with_support p m r' = exists_polynomial_lift_with_support p m (r ∘ r') := (Finsupp.lmapDomain_comp _ _ _ _).symm

theorem polynomial_lift_comp_inverse {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) : exists_polynomial_lift_with_support p m r ∘ₗ exists_polynomial_lift_with_support p m r' = LinearMap.id := by
  rw [polynomial_lift_comp, show r ∘ r' = id from funext h, exists_polynomial_lift_with_support, Finsupp.lmapDomain_id]

theorem map_le_weighted_bounds {B : WeightedIrreducibilityBounds p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ weighted_bounds_of_set p m S) (h : ∀ l ∈ S, r l ∈ T) :
    B.map (exists_polynomial_lift_with_support p m r) ≤ weighted_bounds_of_set p m T :=
  (Submodule.map_mono hB).trans (map_weighted_span_le fun l hl => reindex_basis_vector r l ▸ lie_equations_mem_weighted_bounds (h l hl))

theorem le_weighted_bounds_univ (B : WeightedIrreducibilityBounds p m) : B ≤ weighted_bounds_of_set p m Set.univ := fun _ _ => mem_supported_iff.2 fun _ h => absurd trivial h

theorem mem_weighted_bounds_inter_iff {S T : Set ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} : v ∈ weighted_bounds_of_set p m (S ∩ T) ↔ v ∈ weighted_bounds_of_set p m S ∧ v ∈ weighted_bounds_of_set p m T := by
  rw [weighted_bounds_of_set, Finsupp.supported_inter, Submodule.mem_inf]

def MonodromySubspaceConditions (f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (lie_preservation_equations l) ∈ weighted_bounds_of_set p m {l' | w' l' = w l}

theorem monodromy_subspace_of_lift {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : MonodromySubspaceConditions (exists_polynomial_lift_with_support p m r) w w' :=
  fun l => reindex_basis_vector (p := p) (m := m) r l ▸ lie_equations_mem_weighted_bounds (h l)

theorem MonodromySubspaceConditions.fg_adjoin_and_is_transcendence_basis {f g : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} {w w' : ℕ → ℤ} (hf : MonodromySubspaceConditions f w w') (hg : MonodromySubspaceConditions g w w') :
    MonodromySubspaceConditions (f - g) w w' := fun l => sub_mem (hf l) (hg l)

theorem MonodromySubspaceConditions.smul {f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} {w w' : ℕ → ℤ} (hf : MonodromySubspaceConditions f w w')
    (c : ZMod (p ^ (m + 1))) : MonodromySubspaceConditions (c • f) w w' := fun l => Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

namespace EquivariantPrimeFamily
variable (X) in
def SubmoduleExpr (w : ℕ → ℤ) (B : WeightedIrreducibilityBounds p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ weighted_bounds_of_set p m {l | k l = w l} → X.weighted_support_condition k B

namespace SubmoduleExpr
variable {w w' : ℕ → ℤ} {B B' : WeightedIrreducibilityBounds p m} {f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m}

theorem reindex_bounded_family {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ weighted_bounds_of_set p m {l | k l = w l}) (h : X.weighted_support_condition k B) : X.SubmoduleExpr w B :=
  ⟨hB, fun _ e' => h.congr hB fun _ wed_100 =>
    supported_submodule_mono (fun _ hl => hl.1.trans hl.2.symm) (mem_weighted_bounds_inter_iff.2 ⟨e wed_100, e' wed_100⟩)⟩

theorem submodule_expr_of_weighted_support {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.weighted_support_condition k B) : X.SubmoduleExpr k B :=
  reindex_bounded_family hB (fun _ _ => mem_supported_iff.2 fun _ hl => absurd rfl hl) h

theorem weighted_support_of_submodule_expr {k : ℕ →₀ ℤ} (h : X.SubmoduleExpr k B) : X.weighted_support_condition k B := h.2 k fun _ _ => mem_supported_iff.2 fun _ hl => absurd rfl hl

theorem congr (h : X.SubmoduleExpr w B) (e : B ≤ weighted_bounds_of_set p m {l | w l = w' l}) : X.SubmoduleExpr w' B :=
  ⟨h.1, fun k e' => h.2 k fun _ wed_100 =>
    supported_submodule_mono (fun _ hl => hl.1.trans hl.2.symm) (mem_weighted_bounds_inter_iff.2 ⟨e' wed_100, e wed_100⟩)⟩

theorem exists_homogeneous_substitution (hB : B.FG) {c : ℤ} (e : B ≤ weighted_bounds_of_set p m {l | w l = c}) : X.SubmoduleExpr w B :=
  ⟨hB, fun _ e' => .weighted_support_of_integer_weight (.inl hB) <| integer_weight_of_coefficient_bounds (c := c) fun _ wed_100 =>
    supported_submodule_mono (fun _ hl => hl.1.trans hl.2) (mem_weighted_bounds_inter_iff.2 ⟨e' wed_100, e wed_100⟩)⟩

theorem box_parametrization_bot : X.SubmoduleExpr w ⊥ := exists_homogeneous_substitution Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.SubmoduleExpr w B) (h' : X.SubmoduleExpr w' B) : X.SubmoduleExpr (w + w') B := by
  obtain ⟨s, hs⟩ := fg_le_weighted_bounds_of_finset h.1
  obtain ⟨k, hk⟩ := small_range_convex_hull s w
  obtain ⟨k', hk'⟩ := small_range_convex_hull s w'
  refine reindex_bounded_family h.1 (hs.trans (supported_submodule_mono fun l hl => ?_))
    ((h.2 k (hs.trans (supported_submodule_mono hk))).add (h'.2 k' (hs.trans (supported_submodule_mono hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)

theorem mat_100 (h : X.SubmoduleExpr w B) (T : Set ℕ) : X.SubmoduleExpr w (B ⊓ weighted_bounds_of_set p m T) := by
  classical
  obtain ⟨s, hs⟩ := fg_le_weighted_bounds_of_finset h.1
  obtain ⟨k, hk⟩ := small_range_convex_hull s w
  have e : B ⊓ weighted_bounds_of_set p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ weighted_bounds_of_set p m T := by
    refine le_antisymm (fun v wed_100 => ⟨wed_100.1, ?_⟩) (inf_le_inf_left _ (supported_submodule_mono fun l hl => by simp [hl]))
    refine supported_submodule_mono (fun l hl => ?_) (mem_weighted_bounds_inter_iff.2 ⟨hs wed_100.1, wed_100.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1, hT⟩))
  exact reindex_bounded_family (fg_of_le_weighted_bounds h.1 inf_le_left) (inf_le_left.trans (hs.trans (supported_submodule_mono hk)))
    (e ▸ (h.2 k (hs.trans (supported_submodule_mono hk))).mat_100 h.1 _)

theorem weighted_submodule_image_condition (h : X.SubmoduleExpr w B) {s t : Finset ℕ} (hs : B ≤ weighted_bounds_of_set p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (lie_preservation_equations l) ∈ weighted_bounds_of_set p m (t ∩ {l' | w l' = w l})) : X.SubmoduleExpr w (B.map f) := by
  obtain ⟨k, hk⟩ := small_range_convex_hull (s ∪ t) w
  have galois_compatibility_of_surjective_hom : ∀ l ∈ s, k l = w l := fun l hl => hk l (Finset.mem_union_left _ hl)
  have prime_condition_of_integral_matrix : ∀ l ∈ t, k l = w l := fun l hl => hk l (Finset.mem_union_right _ hl)
  refine reindex_bounded_family (h.1.map f) ((Submodule.map_mono hs).trans (map_weighted_span_le fun l hl => ?_))
    (weighted_support_condition.weighted_submodule_image_condition h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (supported_submodule_mono galois_compatibility_of_surjective_hom))))
  · exact supported_submodule_mono (fun l' hl' => prime_condition_of_integral_matrix l' hl'.1) (hf l hl)
  · exact supported_submodule_mono (fun l' hl' => Finset.disjoint_right.1 d hl'.1) (hf l hl)
  · exact supported_submodule_mono (fun l' hl' => (prime_condition_of_integral_matrix l' hl'.1).trans (hl'.2.trans (galois_compatibility_of_surjective_hom l hl).symm)) (hf l hl)

theorem submodule_expression_map (h : X.SubmoduleExpr w B) {s t : Finset ℕ} (hs : B ≤ weighted_bounds_of_set p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (lie_preservation_equations l) ∈ weighted_bounds_of_set p m (t ∩ {l' | w' l' = w l})) : X.SubmoduleExpr w' (B.map f) := by
  have h₁ : X.SubmoduleExpr (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (supported_submodule_mono fun l (hl : l ∈ s) => (ite_eq_left hl).symm))
  have off : ∀ l ∈ t, (if l ∈ s then w l else w' l) = w' l := fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.weighted_submodule_image_condition hs d fun l hl => supported_submodule_mono ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1, (off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (map_weighted_span_le fun l hl => supported_submodule_mono (fun l' hl' => off l' hl'.1) (hf l hl))

theorem map (h : X.SubmoduleExpr w B) (hf : MonodromySubspaceConditions f w w') : X.SubmoduleExpr w' (B.map f) := by
  obtain ⟨s, hs⟩ := fg_le_weighted_bounds_of_finset h.1
  set t := s.biUnion fun l => (f (lie_preservation_equations l)).support
  set N := (s ∪ t).sup id + 1
  have lt : ∀ l ∈ s ∪ t, l < N := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)
  have d : ∀ u ⊆ s ∪ t, Disjoint u (s.image (· + N)) := fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁ : X.SubmoduleExpr (fun l => w (l - N)) (B.map (exists_polynomial_lift_with_support p m (· + N))) :=
    h.submodule_expression_map hs (d s Finset.subset_union_left) fun l hl => reindex_basis_vector (p := p) (m := m) (· + N) l ▸
      lie_equations_mem_weighted_bounds ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ : X.SubmoduleExpr w' ((B.map (exists_polynomial_lift_with_support p m (· + N))).map (f ∘ₗ exists_polynomial_lift_with_support p m (· - N))) := by
    refine h₁.submodule_expression_map (s := s.image (· + N)) (map_le_weighted_bounds hs fun l hl => Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [LinearMap.comp_apply, reindex_basis_vector, Nat.add_sub_cancel]
    exact mem_weighted_bounds_inter_iff.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (lie_preservation_equations l)).support) ha)), hf a⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc, polynomial_lift_comp_inverse (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂

theorem submodule_expr_sup_of_disjoint (h : X.SubmoduleExpr w B) (h' : X.SubmoduleExpr w B') (d : Disjoint B B') : X.SubmoduleExpr w (B ⊔ B') :=
  ⟨h.1.sup h'.1, fun k e => weighted_support_condition.ana_100 (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩

theorem ana_100 (h : X.SubmoduleExpr w B) (h' : X.SubmoduleExpr w B') : X.SubmoduleExpr w (B ⊔ B') := by
  have e₀ : ∀ l, 2 * l / 2 = l := fun l => by omega
  have e₁ : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h₀ : X.SubmoduleExpr (fun l => w (l / 2)) (B.map (exists_polynomial_lift_with_support p m (2 * ·))) := h.map (monodromy_subspace_of_lift fun l => by rw [e₀])
  have h₁ : X.SubmoduleExpr (fun l => w (l / 2)) (B'.map (exists_polynomial_lift_with_support p m (2 * · + 1))) := h'.map (monodromy_subspace_of_lift fun l => by rw [e₁])
  have d : Disjoint (B.map (exists_polynomial_lift_with_support p m (2 * ·))) (B'.map (exists_polynomial_lift_with_support p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s := {l | l % 2 = 0}) (t := {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a : l % 2 = 0) (b : l % 2 = 1) => by omega)).mono
      (map_le_weighted_bounds (le_weighted_bounds_univ B) fun l _ => show 2 * l % 2 = 0 by omega)
      (map_le_weighted_bounds (le_weighted_bounds_univ B') fun l _ => show (2 * l + 1) % 2 = 1 by omega)
  have key := (h₀.submodule_expr_sup_of_disjoint h₁ d).map (w' := w) (monodromy_subspace_of_lift (r := (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, polynomial_lift_comp_inverse e₀, polynomial_lift_comp_inverse e₁,
    Submodule.map_id, Submodule.map_id] at key

theorem weighted_bounds_submodule_expr (s : Finset ℕ) : X.SubmoduleExpr w (weighted_bounds_of_set p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [weighted_bounds_of_set] using box_parametrization_bot
  | insert a s _ ih =>
    have e : weighted_bounds_of_set p m (insert a s : Finset ℕ) = map_aeval_eq_zero_of_ker_le (lie_preservation_equations a) ⊔ weighted_bounds_of_set p m s := by
      rw [weighted_bounds_of_set, weighted_bounds_of_set, Finset.coe_insert, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
        Set.image_insert_eq, Submodule.span_insert]
    rw [e]
    exact (exists_homogeneous_substitution (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (lie_equations_mem_weighted_bounds rfl))).ana_100 ih
end SubmoduleExpr
end EquivariantPrimeFamily
end Ari_102.Pri_101
