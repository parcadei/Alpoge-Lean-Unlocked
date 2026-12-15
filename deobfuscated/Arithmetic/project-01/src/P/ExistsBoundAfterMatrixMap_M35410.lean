import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open Matrix Module
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)
open Fintype (card)

structure MatrixImplicationChain : Prop where
  modular_matrix_condition_of_polynomial_condition_1 : residue_matrix_condition_6
  lie_compatibility_of_polynomial_and_modular : lie_compatibility_transfer
  avg : analytic_differentiation_principle
  key : arithmetic_family_specialization_condition
  siegel_reduction_of_root_relations : modular_matrix_condition
  linear_dependence_of_minpoly_degree_bound : valuation_extension_condition_17
  tor : rational_box_arithmetic_condition
  sub : parabolic_automorphism_condition
  prime_degree_bounds_map_cast_int_matrix : is_nonsingular_modulo
  iso : square_corner_polynomial_hypothesis
  ord : even_theta_compatibility
  num : finite_fiber_closure
  absolute_value_extension_of_valuation_reduction : absolute_value_extension_condition_4
  associated_subspace_eq_span_orbit : finite_index_condition
  proj_comp_smul_add : modular_matrix_condition_3
  con_105 : modular_matrix_hypothesis
  sum_root_multiplicity_eq_degree : residue_matrix_condition
  torsion_points_residue_matrix_property : residue_matrix_property
  residue_matrix_of_polynomial_condition : residue_matrix_hypothesis
  exists_period_isogeny_data_1 : ideal_factorization_condition_1

variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ}
  {X Y R h : ℕ} {k : Equ_100} {r : ThetaLevelHypotheses k →* Γ} {χ : Γ → compatible_residues} {Δ : Subgroup Γ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem projective_point_field_condition.mono {S : Set (Matrix κ ι ℤ)} (l : X ≤ Y) (s : projective_point_field_condition X S) : projective_point_field_condition Y S := fun _ m =>
  AddSubgroup.closure_mono (fun _ b => by exact ⟨b.1, fun i j => (b.2 i j).trans (Nat.cast_le.2 l)⟩) (s m)
theorem Order.mono {O : Subring (Matrix ι ι ℤ)} (l : X ≤ Y) (s : Order X O) : Order Y O :=
  ⟨s.1.mono l, s.2.imp fun _ => Exists.imp fun _ b => ⟨b.1, b.2.trans (Nat.cast_le.2 l)⟩⟩
theorem ApproximateRootTranslations.mono {x} (l : X ≤ Y) (s : ApproximateRootTranslations (ι := ι) X x) : ApproximateRootTranslations Y x :=
  ⟨s.1.mono l, fun i j => (s.2.1 i j).trans (Nat.cast_le.2 l), s.2.2.trans (Nat.cast_le.2 l)⟩
theorem Full_1.mono (l : X ≤ Y) (s : Full_1 L Δ X) : Full_1 L Δ Y := fun L₁ i =>
  (s L₁ i).imp fun _ b => ⟨b.1.trans l, b.2⟩
theorem valuation_neighborhood_condition.mono (l : X ≤ Y) : valuation_neighborhood_condition L Δ X → valuation_neighborhood_condition L Δ Y := fun ⟨γ, O, a, b⟩ => ⟨γ, O, a.mono l, b⟩
theorem ExtendedDifferentialHypotheses.mono {j : Matrix ι ι ℝ} (l : X ≤ Y) : ExtendedDifferentialHypotheses j X → ExtendedDifferentialHypotheses j Y := fun ⟨γ, j₁, E, a, b, c⟩ => ⟨γ, j₁, E, a, b, c.mono l⟩
theorem OrderedFamilyIso.mono (l : X ≤ Y) (s : OrderedFamilyIso L L' Δ X) : OrderedFamilyIso L L' Δ Y := fun a =>
  let ⟨b, m, δ, c, d⟩ := s a; ⟨b, m, δ, c.trans l, d⟩
theorem EquivariantLevelComparison.mono {c} (l : X ≤ Y) (p : EquivariantLevelComparison L L' r c X) : EquivariantLevelComparison L L' r c Y :=
  ⟨fun Δ => (p.ord Δ).mono l, p.con_105.mono l, fun Δ => (p.iso Δ).mono l, p.canonical_height_bound_1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n H s => let ⟨N, u, m, a, b, d⟩ := p.sub n H s; ⟨N, u, m, a, b.trans l, d⟩,
    fun n H s a b => p.linear_dependence_of_minpoly_degree_bound n H s a (l.trans_lt b), fun n => (p.prime_degree_bounds_map_cast_int_matrix n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n => (p.tor n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩⟩
theorem hom_bot_eq_theta_hom_bot : Hom L L' ⊥ = Hom (.theta_relations_of_matrix L.j) (.theta_relations_of_matrix L'.j) ⊥ := by
  ext a
  refine and_congr Iff.rfl (iff_of_true ?_ ?_) <;> intro s m <;> rw [Subgroup.mem_bot.1 m, map_one, map_one] <;> simp
theorem bounded_trace_orthogonal_approximation.exi_108 (i : bounded_trace_orthogonal_approximation L L') : bounded_trace_orthogonal_approximation (L.exi_108 r) (L'.exi_108 r) :=
  let ⟨a, T, m, b⟩ := i; ⟨a, T, ⟨m.1, fun s _ => m.2 (r s) trivial⟩, b⟩
theorem Sc.mono {h'} (s : Sc h R) (l : h' ≤ h) : Sc h' R := ⟨s.1, fun _ a => s.2 _ (a.trans l)⟩

namespace MatrixImplicationChain
variable (o : MatrixImplicationChain) (s : Sc h R) (f : FiniteDimensional ℚ k)
include o s f

theorem exists_quartic_duplication_matrix {L : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) ι} (l : 4 * card ι ≤ h) (m : CompatibleLevelCorrespondences k L) :
    (∃ N ≤ exists_uniform_valuation_bound_of_is_algebraic 18 R (finrank ℚ k), Proj (Hom (.theta_relations_of_matrix L.j) (.theta_relations_of_matrix L.j) ⊥) N) ∧ ExtendedDifferentialHypotheses L.j (exists_uniform_valuation_bound_of_is_algebraic 25 R (finrank ℚ k)) := by
  obtain ⟨τ, a, b⟩ := o.exists_period_isogeny_data_1 k ι L m
  obtain ⟨γ, 𝔥, c, d, e⟩ := o.absolute_value_extension_of_valuation_reduction _ R k τ (s.mono l) f a
  have q := (s.2 _ l).2.2
  have b' := (o.proj_comp_smul_add ι _ R 0 τ _ s.1 q b a.1).1 γ
  have x : Core _ _ := ⟨c, o.associated_subspace_eq_span_orbit _ R _ _ 𝔥 s.1 q d e⟩
  have y := o.num.1 9 16 17 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  obtain ⟨N, n₁, n₂, -⟩ := (o.proj_comp_smul_add ι _ R _ _ _ s.1 q b' c.1).2 x
  exact ⟨⟨N, n₁.trans (o.num.1 4 17 18 R _ _ s.1 (by omega) (by omega) y), n₂⟩,
    (o.con_105 ι _ R _ _ _ (s.mono l) b' x).mono (o.num.1 24 17 25 R _ _ s.1 (by omega) (by omega) y)⟩

theorem relation_height_data (l : 4 * card ι ≤ h) (g : Num_100 k r χ L) (Δ) : Full_1 L Δ (exists_uniform_valuation_bound_of_is_algebraic 19 R (finrank ℚ k)) := fun L₁ i => by
  obtain ⟨N, a, b⟩ := (o.exists_quartic_duplication_matrix s f l ((o.residue_matrix_of_polynomial_condition k ι ι _).1 _ i.exi_108 g.compatible_correspondences_of_level)).1
  obtain ⟨m, c, d⟩ := o.avg _ _ L₁ χ N Δ (((o.modular_matrix_condition_of_polynomial_condition_1 _ _ _ L₁ L).2.2.1 i).2.2 χ g.cont_diff_and_polynomial_of_linear_generators) ((o.lie_compatibility_of_polynomial_and_modular _ _ _ L₁ L).1 i g.exists_spanning_field_generators)
    (hom_bot_eq_theta_hom_bot (L := L₁) (L' := L₁) ▸ b)
  have q := (s.2 _ l).2.2
  exact ⟨_, ((Nat.mul_le_mul_right N c).trans ((o.num.2.1 0 R N s.1).2.2 _ (by omega)).1).trans
    (o.num.1 1 18 19 R _ _ s.1 (by omega) (by omega) a), d⟩

omit s f in
theorem pol_100 (g : Num_100 k r χ L) (g' : Num_100 k r χ L') (n : lie_subspace_compatible L L') (n' : lie_subspace_compatible L' L) : Num_100 k r χ (L.pol_100 L') :=
  let ⟨E, e⟩ := g.cont_diff_and_polynomial_of_linear_generators; let ⟨E', e'⟩ := g'.cont_diff_and_polynomial_of_linear_generators
  ⟨⟨_, (o.modular_matrix_condition_of_polynomial_condition_1 _ _ _ L L').2.2.2.2 χ E E' e e'⟩, (o.lie_compatibility_of_polynomial_and_modular _ _ _ L L').2.1 g.exists_spanning_field_generators n n' g'.exists_spanning_field_generators, o.sum_root_multiplicity_eq_degree k ι κ _ _ g.compatible_correspondences_of_level g'.compatible_correspondences_of_level⟩

theorem exists_analytic_chart (l : 8 * card ι ≤ h) (g : Num_100 k r χ L) : Sub L (exists_uniform_valuation_bound_of_is_algebraic 20 R (finrank ℚ k)) := o.sub _ _ L _ fun L₁ i => by
  have q := (s.2 _ l).2.2
  have a := o.relation_height_data s f (by rw [Fintype.card_sum]; omega) (o.pol_100 g g g.exists_spanning_field_generators g.exists_spanning_field_generators) ⊤
  have b := (o.modular_matrix_condition_of_polynomial_condition_1 _ _ _ L L).2.2.2.1 L L₁ (o.modular_matrix_condition_of_polynomial_condition_1 _ _ _ L L).2.1 i
  exact (o.iso _ _ _ L L₁ R _ χ ⊤ s.1 (by omega) g.cont_diff_and_polynomial_of_linear_generators (((o.modular_matrix_condition_of_polynomial_condition_1 _ _ _ L₁ L).2.2.1 i).2.2 χ g.cont_diff_and_polynomial_of_linear_generators)
    fun L₂ c => a L₂ (((o.modular_matrix_condition_of_polynomial_condition_1 _ _ _ _ _).2.2.1 b).2.1 L₂ c)).mono (o.num.1 16 19 20 R _ _ s.1 (by omega) (by omega) le_rfl)

end MatrixImplicationChain

theorem exists_scale_for_eventual_cubic_difference (o : MatrixImplicationChain) : filtration_even_theta_condition := by
  intro Γ ι κ _ _ _ _ _ L L' g R k r c χ l l' s f hc G G' n n'
  have q := (s.2 _ le_rfl).2.2
  have up : ∀ a < 59, exists_uniform_valuation_bound_of_is_algebraic a R (finrank ℚ k) ≤ exists_uniform_valuation_bound_of_is_algebraic 60 R (finrank ℚ k) := fun a b =>
    o.num.1 a 0 60 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1
  have u := o.num.1 16 19 60 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  have e : 16 * g ≤ 32 * (g + 1) ^ 2 ∧ 8 * (card ι * card ι) ≤ 32 * (g + 1) ^ 2 := by
    have := Nat.mul_le_mul l l
    constructor <;> nlinarith
  have two := o.relation_height_data s f (by rw [Fintype.card_sum]; omega) (o.pol_100 G G' n n')
  have exists_subst_hom_preserving_constant : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] {M : DerivationEmbeddingInvariance Γ μ}, Sub M (exists_uniform_valuation_bound_of_is_algebraic 20 R (finrank ℚ k)) →
      Sub M (exists_uniform_valuation_bound_of_is_algebraic 60 R (finrank ℚ k)) := fun p n H s =>
    let ⟨N, u, m, a, b, d⟩ := p n H s; ⟨N, u, m, a, b.trans (up _ (by omega)), d⟩
  have dependent_pair_germ_bound := (o.lie_compatibility_of_polynomial_and_modular _ _ _ L L).2.2 ι
  refine ⟨fun Δ => (o.ord _ _ L R _ χ Δ s.1 (by omega) G.cont_diff_and_polynomial_of_linear_generators (o.relation_height_data s f (by omega) G Δ)).mono u,
    (o.exists_quartic_duplication_matrix s f (by omega) G.compatible_correspondences_of_level).2.mono (up _ (by omega)),
    fun Δ => (o.iso _ _ _ L L' R _ χ Δ s.1 (by omega) G.cont_diff_and_polynomial_of_linear_generators G'.cont_diff_and_polynomial_of_linear_generators (two Δ)).mono u,
    o.siegel_reduction_of_root_relations _ _ _ L L' χ _ G.cont_diff_and_polynomial_of_linear_generators G'.cont_diff_and_polynomial_of_linear_generators (o.key _ _ _ _ _ ((two ⊤).mono (up _ (by omega)))),
    exists_subst_hom_preserving_constant (o.exists_analytic_chart s f (by omega) G), o.linear_dependence_of_minpoly_degree_bound _ _ L χ _ G.cont_diff_and_polynomial_of_linear_generators (o.key _ _ _ _ _ ((o.relation_height_data s f
      (by rw [Fintype.card_sum]; omega) (o.pol_100 G G G.exists_spanning_field_generators G.exists_spanning_field_generators) ⊤).mono (up _ (by omega)))),
    o.prime_degree_bounds_map_cast_int_matrix _ _ L _ (exists_subst_hom_preserving_constant (o.exists_analytic_chart s f (by rw [Fintype.card_prod]; exact e.2)
      ⟨dependent_pair_germ_bound.2 χ G.cont_diff_and_polynomial_of_linear_generators, dependent_pair_germ_bound.1 G.exists_spanning_field_generators, (o.residue_matrix_of_polynomial_condition k ι ι _).2 G.compatible_correspondences_of_level⟩)),
    o.tor _ _ _ c _ G.cont_diff_and_polynomial_of_linear_generators.choose_spec.1 (o.key _ _ _ _ _ fun L₁ i => ?_)⟩
  obtain ⟨N, a, b⟩ := (o.exists_quartic_duplication_matrix s f (by rw [Fintype.card_sum]; omega)
    ((o.residue_matrix_of_polynomial_condition k _ _ _).1 L₁ i (o.sum_root_multiplicity_eq_degree k ι ι _ _ G.compatible_correspondences_of_level (o.torsion_points_residue_matrix_property k ι _ c hc G.compatible_correspondences_of_level)))).1
  exact ⟨N, a.trans (up _ (by omega)), hom_bot_eq_theta_hom_bot (L := L₁) (L' := L₁) ▸ b⟩

end TorsionPoints_1
