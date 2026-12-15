import P.CutOutInWeight_M59887

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.ArithmeticPlaces
open Set SiegelGeometry.F differential_continuity_condition.ControlledDifferentialFactorization

theorem lie_102 {α I : Type} [Fintype I] {S : I → Set α} {c : ℕ} (h : ∀ i, (S i).encard ≤ c) {T : Set α} (k : ∀ x ∈ T, ∃ i, x ∈ S i) :
    T.encard ≤ (Fintype.card I * c : ℕ) := by
  classical
  have : ∀ s : Finset I, (⋃ i ∈ s, S i).encard ≤ (s.card * c : ℕ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s n ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem n, add_one_mul, add_comm, Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (h i) ih)
  exact (encard_le_encard fun x u => let ⟨i, v⟩ := k x u; mem_biUnion (Finset.mem_univ i) v).trans (this .univ)

variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X V W Y : Set A} {𝓕 𝓕' : Set (A → ℂ)} {is_subalgebra_orbit_image h_arg_2979 : Set A → Prop}
variable (a V) in
def tendsto_coeff_sum_smul (q : G ⧸ Λ) : Set A := a q.out '' V
variable (a V) in
def linear_independence_field_intersection (s : Set (G ⧸ Λ)) : Set A := V ∩ ⋂ q ∈ s, tendsto_coeff_sum_smul a V q
variable (c : SeparatingFormFamily a Λ X 𝓕 𝓕')
include c
theorem adjoin_generator_comparison (v : SiegelGeometry.F.Closed_1 X 𝓕 V) {γ} (w : W ⊆ V) (b : W ⊆ a γ '' Y) (y : Y ⊆ linear_independence_field_intersection a V {q : G ⧸ Λ | W ⊆ tendsto_coeff_sum_smul a V q}) : a γ '' Y ⊆ V := by
  have := c.fin
  have exists_uniform_fixed_space_bounds : ∀ q : G ⧸ Λ, W ⊆ tendsto_coeff_sum_smul a V q → a γ '' Y ⊆ tendsto_coeff_sum_smul a V (γ • q) := fun q u => by
    rw [← MulAction.Quotient.mk_smul_out, tendsto_coeff_sum_smul, c.differential_elimination_bound v, smul_eq_mul, c.mul _ _ (closed_subset_cone v)]
    exact image_mono fun x m => mem_iInter₂.1 (y m).2 q u
  have o : tendsto_coeff_sum_smul a V ((1 : G) : G ⧸ Λ) = V := (c.differential_elimination_bound v 1).trans ((image_congr fun x u => (c.act x (closed_subset_cone v u)).1).trans (image_id' V))
  have m : MapsTo (γ • ·) {q : G ⧸ Λ | W ⊆ tendsto_coeff_sum_smul a V q} {q : G ⧸ Λ | W ⊆ tendsto_coeff_sum_smul a V q} := fun q u => b.trans (exists_uniform_fixed_space_bounds q u)
  obtain ⟨q, u, f⟩ := (((toFinite _).injOn_iff_bijOn_of_mapsTo m).1 (MulAction.injective γ).injOn).surjOn (w.trans o.superset)
  exact (exists_uniform_fixed_space_bounds q u).trans ((congrArg (tendsto_coeff_sum_smul a V) f).trans o).subset
variable (n1 : exists_symplectic_action_with_shift) (n : NoetherianHeightHypotheses X 𝓕) (transfer_definable_iff_from_distinguished_model : ∀ {W}, SiegelGeometry.F.matrix_domain_condition X 𝓕 W → SiegelGeometry.F.local_derivation_defect X 𝓕' h_arg_2979 (exists_nsmul_mem_lattice_span a ⊤ W) = SiegelGeometry.F.local_derivation_defect X 𝓕 is_subalgebra_orbit_image W)
include n1 n
theorem sta_101 (w : SiegelGeometry.F.matrix_domain_condition X 𝓕 W) (y : SiegelGeometry.F.matrix_domain_condition X 𝓕 Y) (e : exists_nsmul_mem_lattice_span a ⊤ Y = exists_nsmul_mem_lattice_span a ⊤ W) : ∃ q : G ⧸ Λ, tendsto_coeff_sum_smul a Y q = W := by
  obtain ⟨δ, t, l⟩ := exists_translate_covering_domain n1 n c.definable_of_prime_presentations w y.1 ((subset_lattice_closure c.act (closed_subset_cone w.1)).trans e.superset)
  refine ⟨δ, (c.differential_elimination_bound y.1 δ).trans ((c.strict n.wf w.1 (matrix_domain_condition_image c.act c.definable_of_prime_presentations t y) l ?_).antisymm l)⟩
  rintro _ ⟨x, u, rfl⟩
  exact e.subset ⟨δ, t, x, u, rfl⟩
include transfer_definable_iff_from_distinguished_model
theorem exi_145 (v : SiegelGeometry.F.Closed_1 X 𝓕' V) (w : SiegelGeometry.F.domain_pair_condition X 𝓕' h_arg_2979 V W) : ∃ Y, SiegelGeometry.F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V Y ∧ exists_nsmul_mem_lattice_span a ⊤ Y = W := by
  obtain ⟨Y, y, rfl⟩ := exists_ambient_component c.cl n1 n c.act c.definable_of_prime_presentations w.1
  refine ⟨Y, ⟨y, (subset_lattice_closure c.act (closed_subset_cone y.1)).trans w.2.1, fun Z z l u => ?_⟩, rfl⟩
  rw [← transfer_definable_iff_from_distinguished_model y, ← transfer_definable_iff_from_distinguished_model z]
  exact w.2.2 _ (c.fg_adjoin_and_is_transcendence_basis z) (orbit_saturation_ssubset n1 n c.act c.definable_of_prime_presentations y z l) ((lattice_span_value_mono u).trans ((c.cl V).1 v).2.subset)
theorem up (v : SiegelGeometry.F.Closed_1 X 𝓕 V) (v' : SiegelGeometry.F.Closed_1 X 𝓕 (linear_independence_field_intersection a V {q : G ⧸ Λ | W ⊆ tendsto_coeff_sum_smul a V q})) (w : SiegelGeometry.F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W) :
    SiegelGeometry.F.domain_pair_condition X 𝓕' h_arg_2979 (exists_nsmul_mem_lattice_span a ⊤ (linear_independence_field_intersection a V {q : G ⧸ Λ | W ⊆ tendsto_coeff_sum_smul a V q})) (exists_nsmul_mem_lattice_span a ⊤ W) := by
  refine ⟨c.fg_adjoin_and_is_transcendence_basis w.1, lattice_span_value_mono (subset_inter w.2.1 (subset_iInter₂ fun _ u => u)), fun W' x y z => ?_⟩
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, rfl⟩ := closed_refinement_of_subset c.cl n1 n c.act c.definable_of_prime_presentations x v' z
  obtain ⟨γ, t, b⟩ := exists_translate_covering_domain n1 n c.definable_of_prime_presentations w.1 mixed_anticommutator_eq_scaled_delta.1 ((subset_lattice_closure c.act (closed_subset_cone w.1.1)).trans y.1)
  have h_le_4472 := matrix_domain_condition_image c.act c.definable_of_prime_presentations t mixed_anticommutator_eq_scaled_delta
  have e := orbit_span_image_eq c.act t (closed_subset_cone mixed_anticommutator_eq_scaled_delta.1)
  rw [← e, transfer_definable_iff_from_distinguished_model w.1, transfer_definable_iff_from_distinguished_model h_le_4472]
  exact w.2.2 _ h_le_4472 ⟨b, fun l => y.2 (e.superset.trans (lattice_span_value_mono l))⟩ (adjoin_generator_comparison c v w.2.1 b y2)

omit c n1 n transfer_definable_iff_from_distinguished_model in
theorem local_orbit_comparison : multivariate_polynomial_relation_13 := fun n1 A G _ a Λ X 𝓕 𝓕' is_subalgebra_orbit_image h_arg_2979 c n s1 s2 mul_vec_eq_zero_of_det_ne_zero => by
  have transfer_definable_iff_from_distinguished_model := fun {W} (w : SiegelGeometry.F.matrix_domain_condition X 𝓕 W) => orbit_image_invariance c.cl n1 n c.act c.definable_of_prime_presentations (fun S u γ _ => s1 S u γ) s2 mul_vec_eq_zero_of_det_ne_zero w
  refine ⟨fun V v => le_trans (encard_le_encard fun W => exi_145 c n1 n transfer_definable_iff_from_distinguished_model v) (encard_image_le (exists_nsmul_mem_lattice_span a ⊤) _), fun b => ?_⟩
  have := c.fin
  have := Fintype.ofFinite (Set (G ⧸ Λ) × (G ⧸ Λ))
  choose! rep r1 r2 using fun W (w : SiegelGeometry.F.matrix_domain_condition X 𝓕' W) => exists_ambient_component c.cl n1 n c.act c.definable_of_prime_presentations w
  refine ⟨Fintype.card (Set (G ⧸ Λ) × (G ⧸ Λ)) * b, fun 𝒦 k V v => ?_⟩
  have m : ∀ s : Set (G ⧸ Λ), linear_independence_field_intersection a V s ∈ 𝒦 := fun s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [linear_independence_field_intersection, biInter_empty, inter_univ]
    | insert _ _ ih => rw [linear_independence_field_intersection, biInter_insert, inter_left_comm]; exact (k _ ((k V v).2.1 _)).2.2.1 _ ih
  refine lie_102 (S := fun i : Set (G ⧸ Λ) × (G ⧸ Λ) => (fun W => tendsto_coeff_sum_smul a (rep W) i.2) '' {W | SiegelGeometry.F.domain_pair_condition X 𝓕' h_arg_2979 (exists_nsmul_mem_lattice_span a ⊤ (linear_independence_field_intersection a V i.1)) W})
    (fun i => (encard_image_le _ _).trans (k _ (m i.1)).2.2.2) fun W w => ?_
  obtain ⟨q, e⟩ := sta_101 c n1 n w.1 (r1 _ (c.fg_adjoin_and_is_transcendence_basis w.1)) (r2 _ (c.fg_adjoin_and_is_transcendence_basis w.1))
  exact ⟨(_, q), _, up c n1 n transfer_definable_iff_from_distinguished_model (k V v).1 (k _ (m _)).1 w, e⟩

end finite_scale_index.WeightedAutomorphyFactor.ArithmeticPlaces
