import P.MatrixActionMemOfMapsLe_M35966
set_option autoImplicit false
namespace differential_continuity_condition.ControlledDifferentialFactorization
open Set SiegelGeometry.F
variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

theorem saturation_of_divisor_data {W : Set A} : Closed_1 X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨_, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun _ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun z => c ⟨f, t hf, z, fun _ u => (e.subset u).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ h => h.1, Subset.antisymm (fun x u => ⟨h1 u, fun _ h => h.2 x u⟩)
    fun x u => by_contra fun n => let ⟨f, evr_100, blm_100, def_100⟩ := h2 x u.1 n; blm_100 (u.2 f ⟨evr_100, def_100⟩)⟩⟩
theorem relative_closed_intersection {ι : Type} {I : Set ι} {W : ι → Set A} (h : ∀ i ∈ I, Closed_1 X 𝓕 (W i)) :
    Closed_1 X 𝓕 {x ∈ X | ∀ i ∈ I, x ∈ W i} := saturation_of_divisor_data.2 ⟨fun _ u => u.1, fun x u n => by
  obtain ⟨i, hi, b⟩ : ∃ i ∈ I, x ∉ W i := by_contra fun c => n ⟨u, fun i hi => by_contra fun z => c ⟨i, hi, z⟩⟩
  obtain ⟨f, evr_100, blm_100, def_100⟩ := (saturation_of_divisor_data.1 (h i hi)).2 x u b
  exact ⟨f, evr_100, blm_100, fun σ v => def_100 σ (v.2 i hi)⟩⟩
def polynomial_family_on (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, Closed_1 X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
def GeneralPosition_1 (X : Set A) (𝓕 : Set (A → ℂ)) : Prop := ∀ V, matrix_domain_condition X 𝓕 V → ∀ 𝒵 : Set (Set A), 𝒵.Countable →
  (∀ Z ∈ 𝒵, Closed_1 X 𝓕 Z) → V ⊆ ⋃₀ 𝒵 → ∃ Z ∈ 𝒵, V ⊆ Z
theorem closed_sets_well_founded_iff : polynomial_family_on X 𝓕 ↔ WellFoundedLT {W // Closed_1 X 𝓕 W} := by
  refine ⟨fun h => WellFounded.wellFounded_iff_has_min.2 fun s hs => ?_, fun h 𝒞 ⟨Y, hY⟩ hc => ?_⟩
  · obtain ⟨_, ⟨Y, hY, rfl⟩, m⟩ := h (Subtype.val '' s) (hs.image _) (forall_mem_image.2 fun Y _ => Y.2)
    exact ⟨Y, hY, fun Z int_109 l => l.not_ge (m ⟨Z, int_109, rfl⟩ l.le)⟩
  · obtain ⟨Z, int_109, m⟩ := WellFounded.has_min h {Z | Z.1 ∈ 𝒞} ⟨⟨Y, hc Y hY⟩, hY⟩
    exact ⟨Z.1, int_109, fun W hW l => by_contra fun n => m ⟨W, hc W hW⟩ hW (lt_of_le_not_ge l n)⟩

structure SeparatingFormFamily (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ)) : Prop where
  act : is_invariant_set a ⊤ X
  fin : Λ.FiniteIndex
  empty : Closed_1 X 𝓕 ∅
  union : ∀ Y Z, Closed_1 X 𝓕 Y → Closed_1 X 𝓕 Z → Closed_1 X 𝓕 (Y ∪ Z)
  mv : ∀ W, Closed_1 X 𝓕 W → ∀ γ, Closed_1 X 𝓕 (a γ '' W)
  inv : ∀ W, Closed_1 X 𝓕 W → ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W
  cl : ∀ W, Closed_1 X 𝓕' W ↔ Closed_1 X 𝓕 W ∧ exists_nsmul_mem_lattice_span a ⊤ W = W

variable (c : SeparatingFormFamily a Λ X 𝓕 𝓕') {W : Set A}
include c
theorem SeparatingFormFamily.mul (δ γ : G) (h : W ⊆ X) : a (δ * γ) '' W = a δ '' (a γ '' W) := by
  rw [image_image]
  exact image_congr fun x u => ((c.act x (h u)).2 γ trivial).2 δ trivial
theorem SeparatingFormFamily.differential_elimination_bound (h : Closed_1 X 𝓕 W) (γ : G) : a (γ : G ⧸ Λ).out '' W = a γ '' W := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  have w := closed_subset_cone h
  rw [hs, c.mul _ _ w]
  exact congrArg _ (Subset.antisymm (image_subset_iff.2 (c.inv W h s s.2)) fun x u =>
    image_mono (image_subset_iff.2 (c.inv W h _ (inv_mem s.2))) ((inv_action_image_action_image c.act trivial w).superset u))
theorem SeparatingFormFamily.definable_of_prime_presentations : invariant_function_family a ⊤ X 𝓕 := fun W h =>
  have := c.fin
  ⟨(finite_range fun q : G ⧸ Λ => a q.out '' W).subset fun _ ⟨γ, _, e⟩ => ⟨γ, (c.differential_elimination_bound h γ).trans e.symm⟩,
    fun γ _ => c.mv W h γ⟩
theorem SeparatingFormFamily.exists_nsmul_mem_lattice_span (h : Closed_1 X 𝓕 W) : Closed_1 X 𝓕' (exists_nsmul_mem_lattice_span a ⊤ W) := by
  refine (c.cl _).2 ⟨?_, top_saturation_saturation c.act (closed_subset_cone h)⟩
  have k : ∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, Closed_1 X 𝓕 Y) → Closed_1 X 𝓕 (⋃₀ 𝒞) := fun 𝒞 f => by
    induction 𝒞, f using Set.Finite.induction_on with
    | empty => exact fun _ => sUnion_empty.symm ▸ c.empty
    | insert _ _ ih =>
      exact fun u => sUnion_insert _ _ ▸ c.union _ _ (forall_mem_insert.1 u).1 (ih (forall_mem_insert.1 u).2)
  rw [orbit_eq_union_images]
  exact k _ (c.definable_of_prime_presentations W h).1 fun _ ⟨γ, _, e⟩ => e ▸ c.mv W h γ
theorem SeparatingFormFamily.polynomial_family_transfer (h : polynomial_family_on X 𝓕') : polynomial_family_on X 𝓕 := by
  have := c.fin
  have := closed_sets_well_founded_iff.1 h
  let Φ : {W // Closed_1 X 𝓕 W} → Set (G ⧸ Λ) → {W // Closed_1 X 𝓕' W} := fun W I =>
    ⟨_, c.exists_nsmul_mem_lattice_span (relative_closed_intersection (I := I) fun q _ => c.mv W.1 W.2 q.out)⟩
  have m : Monotone Φ := fun W W' l I => lattice_span_value_mono fun x u => ⟨u.1, fun q hq => image_mono l (u.2 q hq)⟩
  refine closed_sets_well_founded_iff.2 (StrictMono.wellFoundedLT (f := Φ) fun W W' l => lt_of_le_not_ge (m l.le) fun e => l.not_ge fun x hx => ?_)
  have w := closed_subset_cone W.2
  have w' := closed_subset_cone W'.2
  obtain ⟨δ, -, y, ⟨-, hy⟩, rfl⟩ := e {q | x ∈ a q.out '' W'.1} (subset_lattice_closure c.act (fun _ u => u.1) ⟨w' hx, fun _ u => u⟩)
  have one : ∀ V : {W // Closed_1 X 𝓕 W}, a ((1 : G) : G ⧸ Λ).out '' V.1 = V.1 := fun V =>
    (c.differential_elimination_bound V.2 1).trans ((image_congr fun x u => (c.act x (closed_subset_cone V.2 u)).1).trans (image_id' _))
  have k : {q : G ⧸ Λ | a δ y ∈ a q.out '' W.1} = {q | a δ y ∈ a q.out '' W'.1} :=
    eq_of_subset_of_ncard_le (fun q u => image_mono l.le u) (ncard_le_ncard_of_injOn (δ • ·) (fun q hq => by
      have := c.differential_elimination_bound W.2 (δ * q.out)
      rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_eq_mul, c.mul _ _ w] at this
      exact this.superset ⟨y, hy q hq, rfl⟩) (MulAction.injective δ).injOn)
  exact (one W).subset (k.superset ((one W').superset hx))
theorem SeparatingFormFamily.strict (h : polynomial_family_on X 𝓕) {Y Z : Set A} (hY : Closed_1 X 𝓕 Y) (int_109 : matrix_domain_condition X 𝓕 Z) (l : Y ⊆ Z)
    (u : Z ⊆ SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ Y) : Z ⊆ Y := by
  obtain ⟨_, ⟨γ, -, rfl⟩, u⟩ := exists_closed_cover_member c.empty c.union int_109 (c.definable_of_prime_presentations Y hY).1
    (fun _ ⟨γ, _, e⟩ => e ▸ c.mv Y hY γ) (orbit_eq_union_images (a := a) (Γ := ⊤) Y ▸ u)
  have y := closed_subset_cone hY
  have z := closed_subset_cone int_109.1
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ => a δ '' Z) (range_nonempty _) (forall_mem_range.2 (c.mv Z int_109.1))
  have b : a (δ * γ⁻¹) '' Z ⊆ a δ '' Y := by
    rw [c.mul _ _ z]
    exact image_mono ((image_mono u).trans (inverse_image_image_of_invariant c.act trivial y).subset)
  exact (inverse_image_image_of_invariant c.act (γ := δ) trivial z).superset.trans
    ((image_mono ((m ⟨_, rfl⟩ (b.trans (image_mono l))).trans b)).trans (inverse_image_image_of_invariant c.act trivial y).subset)
theorem SeparatingFormFamily.fg_adjoin_and_is_transcendence_basis (h : matrix_domain_condition X 𝓕 W) : matrix_domain_condition X 𝓕' (SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ W) :=
  have s := subset_lattice_closure c.act (closed_subset_cone h.1)
  ⟨c.exists_nsmul_mem_lattice_span h.1, h.2.1.mono s, fun Y Z y z u => (h.2.2 Y Z ((c.cl Y).1 y).1 ((c.cl Z).1 z).1 (s.trans u)).imp
    (fun l => (lattice_span_value_mono l).trans ((c.cl Y).1 y).2.subset) fun l => (lattice_span_value_mono l).trans ((c.cl Z).1 z).2.subset⟩
theorem SeparatingFormFamily.algebra_tower_comparison (h : polynomial_family_on X 𝓕') (b : BddAbove (exists_convex_interpolation_data X 𝓕' X)) : NoetherianHeightHypotheses X 𝓕 :=
  ⟨c.empty, c.union, c.polynomial_family_transfer h, BddAbove.mono (s := exists_convex_interpolation_data X 𝓕 X) (t := exists_convex_interpolation_data X 𝓕' X) (fun _ ⟨f, f1, f2⟩ => Exists.intro (fun i => SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ (f i)) ⟨
    fun i j l => lt_of_le_not_ge (lattice_span_value_mono (f1 l).le) fun u => (f1 l).not_ge (c.strict (c.polynomial_family_transfer h) (f2 i).1.1 (f2 j).1
      (f1 l).le ((subset_lattice_closure c.act (f2 j).2).trans u)), fun i => ⟨c.fg_adjoin_and_is_transcendence_basis (f2 i).1, orbit_subset_of_invariant c.act (f2 i).2⟩⟩) b⟩
theorem SeparatingFormFamily.gen (n1 : exists_symplectic_action_with_shift) (n : NoetherianHeightHypotheses X 𝓕) (h : GeneralPosition_1 X 𝓕') : GeneralPosition_1 X 𝓕 := fun V v 𝒵 map_zeta_ratio_inv_action determinant_product_equations_of_fintype u => by
  have i := fun Z int_109 => (n1 A X 𝓕 n).1 V Z v.1 (determinant_product_equations_of_fintype Z int_109)
  obtain ⟨_, ⟨Z, int_109, rfl⟩, b⟩ := h _ (c.fg_adjoin_and_is_transcendence_basis v) _ (map_zeta_ratio_inv_action.image fun Z => SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ (V ∩ Z))
    (forall_mem_image.2 fun Z int_109 => c.exists_nsmul_mem_lattice_span (i Z int_109))
    fun _ ⟨γ, t, x, hx, e⟩ => let ⟨Z, int_109, m⟩ := u hx; ⟨_, ⟨Z, int_109, rfl⟩, γ, t, x, ⟨hx, m⟩, e⟩
  exact ⟨Z, int_109, (c.strict n.wf (i Z int_109) v inter_subset_left
    ((subset_lattice_closure c.act (closed_subset_cone v.1)).trans b)).trans inter_subset_right⟩
theorem SeparatingFormFamily.opt (n1 : exists_symplectic_action_with_shift) (n : NoetherianHeightHypotheses X 𝓕) {is_subalgebra_orbit_image h_arg_2979 : Set A → Prop} (s1 : ∀ S, is_subalgebra_orbit_image S → ∀ γ ∈ (⊤ : Subgroup G), is_subalgebra_orbit_image (a γ '' S))
    (s2 : ∀ S', h_arg_2979 S' ↔ ∃ S, is_subalgebra_orbit_image S ∧ S' = SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ S) (mul_vec_eq_zero_of_det_ne_zero : zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image) (h : witt_lift_matrix_differential_condition X 𝓕' h_arg_2979) :
    witt_lift_matrix_differential_condition X 𝓕 is_subalgebra_orbit_image := fun V₀ v₀ => by
  by_contra reduction_of_canonical_height_hypotheses
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | matrix_domain_condition X 𝓕 V ∧ ¬ {W | domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W}.Finite} ⟨V₀, v₀, reduction_of_canonical_height_hypotheses⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have is_semisimple_ad_of_commuting := fun {W} (w : matrix_domain_condition X 𝓕 W) => subset_lattice_closure c.act (closed_subset_cone w.1)
  have transfer_definable_iff_from_distinguished_model := fun {W} (w : matrix_domain_condition X 𝓕 W) => orbit_image_invariance c.cl n1 n c.act c.definable_of_prime_presentations s1 s2 mul_vec_eq_zero_of_det_ne_zero w
  have f1 := (h _ (c.fg_adjoin_and_is_transcendence_basis v)).biUnion fun W' u => (cp W' ((c.cl W').1 u.1.1).1).1
  have f2 := ((c.definable_of_prime_presentations V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => ⋃ V₁ ∈ {Z | Maximal (fun Z => matrix_domain_condition X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z}, {W | domain_pair_condition X 𝓕 is_subalgebra_orbit_image V₁ W})
    fun Y ⟨⟨γ, _, e⟩, u⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1.biUnion fun V₁ b => by_contra fun z =>
      u ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans (b.1.2.trans inter_subset_right))
  refine hV ((f1.union f2).subset fun W ⟨tez_100, twm_100, analytic_tensor_entry⟩ => ?_)
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, evr_100, blm_100⟩ := hW
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := (un _ shifted_commutator_sandwich_eq_zero fun _ u => u.1.1.1).2 W tez_100 ((subset_inter twm_100 evr_100).trans mul_106.subset)
    exact .inr (mem_biUnion ⟨⟨γ, trivial, rfl⟩, blm_100⟩ (mem_biUnion ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⟨tez_100, scaled_product_le_scaled_sq, fun W' x y z =>
      analytic_tensor_entry W' x y (z.trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1.2.trans inter_subset_left))⟩))
  refine .inl (mem_biUnion (x := SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ W) ⟨c.fg_adjoin_and_is_transcendence_basis tez_100, lattice_span_value_mono twm_100, fun W' x y z => ?_⟩
    ⟨⟨tez_100, is_semisimple_ad_of_commuting tez_100⟩, fun Z u l => c.strict n.wf tez_100.1 u.1 l u.2⟩)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, rfl⟩ := closed_refinement_of_subset c.cl n1 n c.act c.definable_of_prime_presentations x v.1 z
  obtain ⟨γ, t, b⟩ := exists_translate_covering_domain n1 n c.definable_of_prime_presentations tez_100 mixed_anticommutator_eq_scaled_delta.1 ((is_semisimple_ad_of_commuting tez_100).trans y.1)
  have h_le_4472 := matrix_domain_condition_image c.act c.definable_of_prime_presentations t mixed_anticommutator_eq_scaled_delta
  have e := orbit_span_image_eq c.act t (closed_subset_cone mixed_anticommutator_eq_scaled_delta.1)
  have evr_100 : a γ '' V ⊆ V := c.strict n.wf v.1 (matrix_domain_condition_image c.act c.definable_of_prime_presentations t v)
    (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
  rw [← e, transfer_definable_iff_from_distinguished_model tez_100, transfer_definable_iff_from_distinguished_model h_le_4472]
  exact analytic_tensor_entry _ h_le_4472 ⟨b, fun l => y.2 (e.superset.trans (lattice_span_value_mono l))⟩ ((image_mono y2).trans evr_100)

omit c
theorem exists_local_analytic_factorization {is_subalgebra_orbit_image : Set A → Prop} (h : GeneralPosition_1 X 𝓕) (matrix_reduction_of_auxiliary_bounds : {S | is_subalgebra_orbit_image S}.Countable) (s1 : ∀ S, is_subalgebra_orbit_image S → matrix_domain_condition X 𝓕 S)
    (s2 : ∀ p ∈ X, ∃ S, IsLeast {S | is_subalgebra_orbit_image S ∧ p ∈ S} S) : zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image := ⟨s1, fun W w => by
  obtain ⟨p, hp, n⟩ := not_subset.1 fun u => (h W w {S | is_subalgebra_orbit_image S ∧ ¬ W ⊆ S} (matrix_reduction_of_auxiliary_bounds.mono fun _ v => v.1)
    (fun S v => (s1 S v.1).1) u).elim fun _ v => v.1.2 v.2
  obtain ⟨S, evr_100, blm_100⟩ := s2 p (closed_subset_cone w.1 hp)
  exact ⟨S, ⟨evr_100.1, by_contra fun z => n ⟨S, ⟨evr_100.1, z⟩, evr_100.2⟩⟩, fun T t => blm_100 ⟨t.1, t.2 hp⟩⟩⟩
theorem exists_prime_le_of_derivative_det_not_mem (n1 : exists_symplectic_action_with_shift) (n : NoetherianHeightHypotheses X 𝓕) (h : GeneralPosition_1 X 𝓕) {D S : Set A} (s1 : Closed_1 X 𝓕 S) (s2 : D ⊆ S)
    (mul_vec_eq_zero_of_det_ne_zero : ∀ x ∈ S, ∃ y ∈ D, ∀ Z, Closed_1 X 𝓕 Z → (x ∈ Z ↔ y ∈ Z)) (e : Closed_1 D 𝓕' ∅)
    (un : ∀ Y Z, Closed_1 D 𝓕' Y → Closed_1 D 𝓕' Z → Closed_1 D 𝓕' (Y ∪ Z)) (cl : ∀ W, Closed_1 D 𝓕' W → Closed_1 D 𝓕 W) :
    polynomial_family_on D 𝓕' ∧ GeneralPosition_1 D 𝓕' := by
  let k : Set A → Set A := fun W => {x ∈ X | ∀ f ∈ {f ∈ 𝓕 | ∀ y ∈ W, f y = 0}, f x = 0}
  have shifted_commutator_sandwich_eq_zero : ∀ W, Closed_1 X 𝓕 (k W) := fun W => ⟨_, fun _ u => u.1, rfl⟩
  have mul_106 : ∀ W, Closed_1 D 𝓕' W → W ⊆ k W := fun W w x u =>
    ⟨closed_subset_cone s1 (s2 (closed_subset_cone w u)), fun _ v => v.2 x u⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ W, Closed_1 D 𝓕' W → ∀ x ∈ D, x ∈ k W → x ∈ W := fun W w x u v => by_contra fun z =>
    let ⟨f, evr_100, blm_100, def_100⟩ := (saturation_of_divisor_data.1 (cl W w)).2 x u z
    blm_100 (v.2 f ⟨evr_100, def_100⟩)
  refine ⟨closed_sets_well_founded_iff.2 ?_, fun V v 𝒵 map_zeta_ratio_inv_action determinant_product_equations_of_fintype u => ?_⟩
  · have := closed_sets_well_founded_iff.1 n.wf
    exact StrictMono.wellFoundedLT (f := fun W : {W // Closed_1 D 𝓕' W} => (⟨_, shifted_commutator_sandwich_eq_zero W.1⟩ : {W // Closed_1 X 𝓕 W}))
      fun W W' l => lt_of_le_not_ge (fun x u => ⟨u.1, fun f v => u.2 f ⟨v.1, fun y t => v.2 y (l.le t)⟩⟩)
        fun b => l.not_ge fun x u => ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ W.2 x (closed_subset_cone W'.2 u) (b (mul_106 _ W'.2 u))
  obtain ⟨i, cp, -⟩ := n1 A X 𝓕 n
  obtain ⟨c1, c2⟩ := cp _ (i _ _ (shifted_commutator_sandwich_eq_zero V) s1)
  have b : ∀ Y ∈ {Y | Maximal (fun Y => matrix_domain_condition X 𝓕 Y ∧ Y ⊆ k V ∩ S) Y}, ∃ Z ∈ 𝒵, Y ⊆ k Z := fun Y y =>
    exists_mem_image.1 (h Y y.1.1 _ (map_zeta_ratio_inv_action.image k) (forall_mem_image.2 fun Z _ => shifted_commutator_sandwich_eq_zero Z) fun x t => by
      obtain ⟨p, p1, p2⟩ := mul_vec_eq_zero_of_det_ne_zero x (y.1.2 t).2
      obtain ⟨Z, int_109, m⟩ := u (ad_mul_vec_eq_inclusion_mul_ad_mul_projection V v.1 p p1 ((p2 _ (shifted_commutator_sandwich_eq_zero V)).1 (y.1.2 t).1))
      exact ⟨_, ⟨Z, int_109, rfl⟩, (p2 _ (shifted_commutator_sandwich_eq_zero Z)).2 (mul_106 Z (determinant_product_equations_of_fintype Z int_109) m)⟩)
  choose! Z evr_100 blm_100 using b
  obtain ⟨_, ⟨Y, y, rfl⟩, t⟩ := exists_closed_cover_member e un v (c1.image Z)
    (forall_mem_image.2 fun Y y => determinant_product_equations_of_fintype _ (evr_100 Y y)) fun x t => by
      have d := closed_subset_cone v.1 t
      obtain ⟨Y, y, m⟩ := c2.subset ⟨mul_106 V v.1 t, s2 d⟩
      exact ⟨_, ⟨Y, y, rfl⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (determinant_product_equations_of_fintype _ (evr_100 Y y)) x d (blm_100 Y y m)⟩
  exact ⟨_, evr_100 Y y, t⟩
theorem projective_image_of_tuple_closure (p2 : BinaryPolynomial_1) {κ : Type} [Fintype κ] {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : ProjectiveImageCriterion X θ 𝒯) :
    GeneralPosition_1 X (exists_valuation_comparison_family θ) := fun V v 𝒵 map_zeta_ratio_inv_action determinant_product_equations_of_fintype u => by
  by_contra n
  have b : ∀ Z ∈ 𝒵, ∃ P : MvPolynomial κ ℂ, (∃ k, P.IsHomogeneous k) ∧ (∃ x ∈ V, MvPolynomial.eval (θ x) P ≠ 0) ∧
      ∀ y ∈ Z, MvPolynomial.eval (θ y) P = 0 := fun Z int_109 => by
    obtain ⟨x, x1, deformed_anticommutator⟩ := not_subset.1 fun l => n ⟨Z, int_109, l⟩
    obtain ⟨_, ⟨k, P, evr_100, -, rfl⟩, blm_100, def_100⟩ := (saturation_of_divisor_data.1 (determinant_product_equations_of_fintype Z int_109)).2 x (closed_subset_cone v.1 x1) deformed_anticommutator
    exact ⟨P, ⟨k, evr_100⟩, ⟨x, x1, blm_100⟩, def_100⟩
  choose! P evr_100 blm_100 def_100 using b
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 m).1 V _ v (map_zeta_ratio_inv_action.biUnion fun Z _ => countable_range fun d => (P Z).coeff d)
  obtain ⟨Z, int_109, t⟩ := u hp
  obtain ⟨k, hk⟩ := evr_100 Z int_109
  obtain ⟨x, x1, deformed_anticommutator⟩ := blm_100 Z int_109
  exact deformed_anticommutator ((l x1).2 _ ⟨k, P Z, hk, fun d => mem_biUnion int_109 ⟨d, rfl⟩, rfl⟩ (def_100 Z int_109 p t))

end differential_continuity_condition.ControlledDifferentialFactorization
