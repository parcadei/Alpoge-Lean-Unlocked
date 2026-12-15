import P.FgAdjoinAndIsTranscendenceBasis_M18852
set_option autoImplicit false
namespace differential_continuity_condition.ControlledDifferentialFactorization
open Set SiegelGeometry.F
variable {A G ι : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

def coordinate_specialization_condition (X : Set A) (𝓕 : Set (A → ℂ)) (T : ι → Set A → Prop) (V : Set A) : Prop := ∃ 𝒰 : Set ι, 𝒰.Finite ∧
  ∀ W, domain_pair_condition X 𝓕 (fun S => ∃ i, T i S) V W → ∃ i ∈ 𝒰, ∃ S, T i S ∧ IsLeast {S | (∃ i, T i S) ∧ W ⊆ S} S

variable (c : SeparatingFormFamily a Λ X 𝓕 𝓕') (n1 : exists_symplectic_action_with_shift) (n : NoetherianHeightHypotheses X 𝓕) {T T' : ι → Set A → Prop}
  (t1 : ∀ i γ, ∃ i', ∀ S, T i S → T i' (a γ '' S)) (t2 : ∀ i S', T' i S' ↔ ∃ S, T i S ∧ S' = SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ S)
  (mul_vec_eq_zero_of_det_ne_zero : zilber_pink_height_bound_2 X 𝓕 fun S => ∃ i, T i S)
include c n1 n t1 t2 mul_vec_eq_zero_of_det_ne_zero
theorem SeparatingFormFamily.transfer_definable_iff_from_distinguished_model {W : Set A} (w : matrix_domain_condition X 𝓕 W) :
    local_derivation_defect X 𝓕' (fun S => ∃ i, T' i S) (SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ W) = local_derivation_defect X 𝓕 (fun S => ∃ i, T i S) W :=
  orbit_image_invariance c.cl n1 n c.act c.definable_of_prime_presentations (fun S ⟨i, h⟩ γ _ => (t1 i γ).imp fun _ u => u S h) (fun S' =>
    ⟨fun ⟨i, h⟩ => ((t2 i S').1 h).imp fun _ u => ⟨⟨i, u.1⟩, u.2⟩, fun ⟨S, ⟨i, h⟩, e⟩ => ⟨i, (t2 i S').2 ⟨S, h, e⟩⟩⟩) mul_vec_eq_zero_of_det_ne_zero w
theorem SeparatingFormFamily.specialization_of_transported_domain (h : ∀ V, matrix_domain_condition X 𝓕 V → coordinate_specialization_condition X 𝓕 T V) (V' : Set A) (v' : matrix_domain_condition X 𝓕' V') :
    coordinate_specialization_condition X 𝓕' T' V' := by
  obtain ⟨V, v, rfl⟩ := exists_ambient_component c.cl n1 n c.act c.definable_of_prime_presentations v'
  refine (h V v).imp fun 𝒰 u => ⟨u.1, fun W' ⟨tez_100, twm_100, analytic_tensor_entry⟩ => ?_⟩
  obtain ⟨W, w, l, rfl⟩ := closed_refinement_of_subset c.cl n1 n c.act c.definable_of_prime_presentations tez_100 v.1 twm_100
  obtain ⟨i, hi, S, b, ⟨-, evr_100⟩, blm_100⟩ := u.2 W ⟨w, l, fun Z z y x => by
    rw [← c.transfer_definable_iff_from_distinguished_model n1 n t1 t2 mul_vec_eq_zero_of_det_ne_zero w, ← c.transfer_definable_iff_from_distinguished_model n1 n t1 t2 mul_vec_eq_zero_of_det_ne_zero z]
    exact analytic_tensor_entry _ (c.fg_adjoin_and_is_transcendence_basis z) (orbit_saturation_ssubset n1 n c.act c.definable_of_prime_presentations w z y) (lattice_span_value_mono x)⟩
  have def_100 := (t2 i _).2 ⟨S, b, rfl⟩
  refine ⟨i, hi, _, def_100, ⟨⟨i, def_100⟩, lattice_span_value_mono evr_100⟩, fun S' ⟨⟨j, p⟩, q⟩ => ?_⟩
  obtain ⟨R, r, rfl⟩ := (t2 j S').1 p
  have r' := (mul_vec_eq_zero_of_det_ne_zero.1 R ⟨j, r⟩).1
  obtain ⟨γ, t, e⟩ := exists_translate_covering_domain n1 n c.definable_of_prime_presentations w r' ((subset_lattice_closure c.act (closed_subset_cone w.1)).trans q)
  exact (lattice_span_value_mono (blm_100 ⟨(t1 j γ).imp fun _ u => u R r, e⟩)).trans (orbit_span_image_eq c.act t (closed_subset_cone r')).subset
theorem SeparatingFormFamily.specialization_of_matrix_domain (h : ∀ V, matrix_domain_condition X 𝓕' V → coordinate_specialization_condition X 𝓕' T' V) (V₀ : Set A) (v₀ : matrix_domain_condition X 𝓕 V₀) :
    coordinate_specialization_condition X 𝓕 T V₀ := by
  by_contra reduction_of_canonical_height_hypotheses
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | matrix_domain_condition X 𝓕 V ∧ ¬ coordinate_specialization_condition X 𝓕 T V} ⟨V₀, v₀, reduction_of_canonical_height_hypotheses⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have is_semisimple_ad_of_commuting := fun {W} (w : matrix_domain_condition X 𝓕 W) => subset_lattice_closure c.act (closed_subset_cone w.1)
  have transfer_definable_iff_from_distinguished_model := fun {W} (w : matrix_domain_condition X 𝓕 W) => c.transfer_definable_iff_from_distinguished_model n1 n t1 t2 mul_vec_eq_zero_of_det_ne_zero w
  have := c.fin
  obtain ⟨𝒰, u1, mem_subfield_of_algebraic_sequence⟩ := h _ (c.fg_adjoin_and_is_transcendence_basis v)
  choose τ hτ using t1
  have f := ((c.definable_of_prime_presentations V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => {Z | Maximal (fun Z => matrix_domain_condition X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z})
    fun Y ⟨⟨γ, _, e⟩, _⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1
  choose! 𝒱 f1 f2 using fun V₁ (u : V₁ ∈ f.toFinset) => (mem_iUnion₂.1 (f.mem_toFinset.1 u)).elim fun Y y =>
    y.elim fun y b => (by_contra fun z => y.2 ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans
      (b.1.2.trans inter_subset_right)) : coordinate_specialization_condition X 𝓕 T V₁)
  refine hV ⟨_, (u1.image2 (fun i (q : G ⧸ Λ) => τ i q.out) finite_univ).union (f.toFinset.finite_toSet.biUnion f1),
    fun W ⟨tez_100, twm_100, analytic_tensor_entry⟩ => ?_⟩
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, evr_100, blm_100⟩ := hW
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := (un _ shifted_commutator_sandwich_eq_zero fun _ u => u.1.1.1).2 W tez_100 ((subset_inter twm_100 evr_100).trans mul_106.subset)
    have connected_invariant_open_comparison := f.mem_toFinset.2 (mem_biUnion ⟨⟨γ, trivial, rfl⟩, blm_100⟩ ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
    exact (f2 V₁ connected_invariant_open_comparison W ⟨tez_100, scaled_product_le_scaled_sq, fun W' x y z => analytic_tensor_entry W' x y (z.trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1.2.trans inter_subset_left))⟩).imp
      fun _ u => ⟨.inr (mem_biUnion connected_invariant_open_comparison u.1), u.2⟩
  obtain ⟨j, hj, _, p, ⟨-, p1⟩, p2⟩ := mem_subfield_of_algebraic_sequence _ ⟨c.fg_adjoin_and_is_transcendence_basis tez_100, lattice_span_value_mono twm_100, fun W' x y z => by
    obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, rfl⟩ := closed_refinement_of_subset c.cl n1 n c.act c.definable_of_prime_presentations x v.1 z
    obtain ⟨γ, t, b⟩ := exists_translate_covering_domain n1 n c.definable_of_prime_presentations tez_100 mixed_anticommutator_eq_scaled_delta.1 ((is_semisimple_ad_of_commuting tez_100).trans y.1)
    have h_le_4472 := matrix_domain_condition_image c.act c.definable_of_prime_presentations t mixed_anticommutator_eq_scaled_delta
    have e := orbit_span_image_eq c.act t (closed_subset_cone mixed_anticommutator_eq_scaled_delta.1)
    have evr_100 : a γ '' V ⊆ V := c.strict n.wf v.1 (matrix_domain_condition_image c.act c.definable_of_prime_presentations t v)
      (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
    rw [← e, transfer_definable_iff_from_distinguished_model tez_100, transfer_definable_iff_from_distinguished_model h_le_4472]
    exact analytic_tensor_entry _ h_le_4472 ⟨b, fun l => y.2 (e.superset.trans (lattice_span_value_mono l))⟩ ((image_mono y2).trans evr_100)⟩
  obtain ⟨R, r, rfl⟩ := (t2 j _).1 p
  have r' := mul_vec_eq_zero_of_det_ne_zero.1 R ⟨j, r⟩
  obtain ⟨γ, t, e⟩ := exists_translate_covering_domain n1 n c.definable_of_prime_presentations tez_100 r'.1 ((is_semisimple_ad_of_commuting tez_100).trans p1)
  obtain ⟨S, ⟨⟨k, s⟩, evr_100⟩, blm_100⟩ := mul_vec_eq_zero_of_det_ne_zero.2 W tez_100
  have l := blm_100 ⟨⟨_, hτ j γ R r⟩, e⟩
  refine ⟨_, .inl ⟨j, hj, γ, trivial, rfl⟩, S, ?_, ⟨⟨k, s⟩, evr_100⟩, blm_100⟩
  rw [l.antisymm (c.strict n.wf (mul_vec_eq_zero_of_det_ne_zero.1 S ⟨k, s⟩).1 (matrix_domain_condition_image c.act c.definable_of_prime_presentations t r') l fun _ ⟨x, u, e⟩ =>
    p2 ⟨⟨k, (t2 k _).2 ⟨S, s, rfl⟩⟩, lattice_span_value_mono evr_100⟩ ⟨γ, t, x, u, e.symm⟩), ← c.differential_elimination_bound r'.1]
  exact hτ j _ R r

end differential_continuity_condition.ControlledDifferentialFactorization
