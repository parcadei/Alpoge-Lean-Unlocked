import P.ExistsIntermediateFieldWithIndepGenera_M33801

set_option autoImplicit false
noncomputable section
namespace Ana_100.W
open MvPolynomial IntermediateField ValuedFieldExtensions_6 Filter

def is_algebraic_of_mem_adjoin_1 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (X : Set Ω) : IntermediateField ℂ Ω := (algebraicClosure (adjoin ℂ X) Ω).restrictScalars ℂ
structure PadicComplexRealization {Ω : Type} [Field Ω] [Algebra ℂ Ω] (s : Ω ≃ₐ[ℂ] Ω) (d : ℕ) (K : IntermediateField ℂ Ω) where
  b : ℕ
  S : DerivationEmbeddingInvariance ℂ
  y : S.ι → Ω
  deg : 0 < b ∧ S.d = d ^ b
  on : S.power_series_evaluation_condition y ∧ y ≠ 0 ∧ trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators y) + 1 = S.n ∧ is_algebraic_of_mem_adjoin_1 (exists_intermediate_field_with_indep_generators y) = K
  step : ∃ c : Ω, (s ^ b) ∘ y = c • S.cont_diff_at_complex_linear_apply y
structure BoundedLatticePairs where
  Ω : Type
  [exists_bounded_conjugate_fields : Field Ω]
  [alg : Algebra ℂ Ω]
  [acl : IsAlgClosed Ω]
  s : Ω ≃ₐ[ℂ] Ω
  d : ℕ
  exi_138 : Nonempty (PadicComplexRealization s d ⊤)
attribute [instance] BoundedLatticePairs.exists_bounded_conjugate_fields BoundedLatticePairs.alg BoundedLatticePairs.acl
abbrev BoundedLatticePairs.F (W : BoundedLatticePairs) := IntermediateField ℂ W.Ω
abbrev BoundedLatticePairs.V (W : BoundedLatticePairs) := ValuationSubring W.Ω
abbrev HeightAxioms := ∀ (ι : Type) [Fintype ι], (ι → ℂ) → ℝ
section
variable {W : BoundedLatticePairs} (h : HeightAxioms) (O : W.V) (K T : W.F)
def EquivariantAnalyticProjection : Prop := is_algebraic_of_mem_adjoin_1 (K : Set W.Ω) = K ∧ ∃ b, 0 < b ∧ ∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K
def total_degree_aeval_le_sq : ℕ := (Algebra.trdeg ℂ K).toNat
def matrix_sequence_congruence {ι : Type} (y : ι → W.Ω) (D : Ideal (MvPolynomial ι ℂ)) : Prop := ∃ j, y j ≠ 0 ∧ valuation_relation_condition O (fun i => y i / y j) D
def auxiliary_matrix_minor (j : ℕ) : Prop := ∀ (m : PadicComplexRealization W.s W.d K) D, matrix_sequence_congruence O m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) = j
def point_set_condition : Prop := Over ℂ O ∧ ∀ Z : Finset W.Ω, 0 ∉ Z → ∀ b, 0 < b → ∃ j, ∀ a ∈ Z, O.valuation ((W.s ^ (b * j)) a) = 1
def lower_span_certificate {K : W.F} (m : PadicComplexRealization W.s W.d K) : Prop := ∀ D, matrix_sequence_congruence O m.y D → ∀ ε > (0 : ℝ), ∀ g ∉ D, ∃ x : m.S.ι → ℂ,
  D ≤ eval_eq_zero_of_mapped_theta_vanishing ℂ x ∧ eval x g ≠ 0 ∧ ∀ᶠ l in atTop, h _ (m.S.cont_diff_at_complex_linear_apply^[l] x) ≤ ε * m.S.d ^ l
def projective_point_field_condition : Prop := point_set_condition O ∧ ∀ (K : W.F) (m : PadicComplexRealization W.s W.d K), lower_span_certificate h O m
def IsSaturated_1 : Prop := ∃ j j', auxiliary_matrix_minor O K j ∧ auxiliary_matrix_minor O T j' ∧ j' + total_degree_aeval_le_sq K = j + total_degree_aeval_le_sq T
def scale_step_condition : Prop := EquivariantAnalyticProjection K ∧ EquivariantAnalyticProjection T ∧ K < T ∧ ∀ K', EquivariantAnalyticProjection K' → K < K' → ¬ K' < T
def not_saturated_of_projection_lt : Prop := ∀ K, EquivariantAnalyticProjection K → K < T → ¬ IsSaturated_1 O K T
def upper_span_certificate {T : W.F} (m : PadicComplexRealization W.s W.d T) : Prop := ∀ Z : Finset W.Ω, 0 ∉ Z → ↑Z ⊆ (T : Set W.Ω) → ∃ (V : W.V) (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ) (D : Ideal m.S.R),
  (∀ a ∈ K, a ∈ V ∧ σ a = a) ∧ (∀ a ∈ exists_intermediate_field_with_indep_generators m.y, σ ((W.s ^ (m.b * n)) a) = (W.s ^ (m.b * n)) a) ∧ matrix_sequence_congruence V m.y D ∧
    Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1 ∧ V.valuation (σ a) = 1) ∧
      ¬ valuation_set_relation_1 V (adjoin ℂ (exists_intermediate_field_with_indep_generators m.y)) (adjoin ℂ (exists_intermediate_field_with_indep_generators (σ ∘ m.y)))
def valuation_subring_index_condition : Prop := ∀ m : PadicComplexRealization W.s W.d T, upper_span_certificate K m
def matrix_transform_compatible (F : W.F) (b : ℕ) : Prop := F.FG ∧ 0 < b ∧ ∀ a ∈ F, (W.s ^ b) a ∈ F
def ConvexEquivariantParametrization : Prop := EquivariantAnalyticProjection K ∧ EquivariantAnalyticProjection T ∧ ∃ u ∉ K, T = is_algebraic_of_mem_adjoin_1 (insert u K) ∧ ∃ b, (∃ F, matrix_transform_compatible F b ∧ u ∈ F) ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K
end
abbrev SurjectiveParabolicLieEndomorphism := ∀ W : BoundedLatticePairs, W.F → Prop
variable (H : SurjectiveParabolicLieEndomorphism) (h : HeightAxioms)
def lattice_pair_relation {W : BoundedLatticePairs} (K T : W.F) : Prop := EquivariantAnalyticProjection K ∧ K ≤ T ∧ H W K ∧ ∀ K' ≤ T, H W K' → K' ≤ K

def uniform_valuative_condition : Prop := ∀ (W : BoundedLatticePairs) (K F : W.F) (b : ℕ), EquivariantAnalyticProjection K → F ≤ K → F.FG → 0 < b → (∀ a ∈ F, (W.s ^ b) a ∈ F) →
  ∀ (n : ℕ) (K' : Fin n → W.F) (m' : ∀ i, PadicComplexRealization W.s W.d (K' i)), (∀ i, K' i ≤ K) →
  ∃ m : PadicComplexRealization W.s W.d K, b ∣ m.b ∧ F ≤ adjoin ℂ (exists_intermediate_field_with_indep_generators m.y) ∧ ∀ i, (m' i).b ∣ m.b ∧ ∀ (V : W.V) D, matrix_sequence_congruence V m.y D → ∃ (e : ℕ) (P : (m' i).S.ι → m.S.R) (c : W.Ω), (∀ j, (P j).IsHomogeneous e) ∧
    (∃ j, P j ∉ D) ∧ (m' i).y = c • fun j => aeval m.y (P j)
def filtration_even_theta_condition : Prop := ∀ (W : BoundedLatticePairs) (K T : W.F), EquivariantAnalyticProjection K → EquivariantAnalyticProjection T → (K < T → total_degree_aeval_le_sq K < total_degree_aeval_le_sq T) ∧ ∀ O, point_set_condition O → (∃! j, auxiliary_matrix_minor O K j) ∧
  (K ≤ T → ∀ j j', auxiliary_matrix_minor O K j → auxiliary_matrix_minor O T j' → j ≤ j' ∧ j' + total_degree_aeval_le_sq K ≤ j + total_degree_aeval_le_sq T)
def intermediate_valuation_condition_58 : Prop := ∀ (W : BoundedLatticePairs) (K T : W.F) (m : PadicComplexRealization W.s W.d T), EquivariantAnalyticProjection K → K ≤ T → upper_span_certificate K m → valuation_subring_index_condition K T
def differential_field_condition_15 : Prop := ∀ W : BoundedLatticePairs, {K : W.F | EquivariantAnalyticProjection K}.Countable
def lattice_pair_of_equivariant_projection : Prop := ∀ (W : BoundedLatticePairs) (T : W.F), EquivariantAnalyticProjection T → ∃ K, lattice_pair_relation H K T
def valued_projection_condition : Prop := ∀ (W : BoundedLatticePairs) (K T : W.F), H W K → ConvexEquivariantParametrization K T → H W T
def integral_differential_tensor_lattice : Prop := ∀ W : BoundedLatticePairs, H W ⊥ ∧ ∀ K, H W K → EquivariantAnalyticProjection K
def even_theta_relations_condition_5 : Prop := ∀ (W : BoundedLatticePairs) (K T : W.F), scale_step_condition K T → ¬ valuation_subring_index_condition K T → (∀ K' ≤ T, H W K' → K' ≤ K) → ConvexEquivariantParametrization K T
def intermediate_valuation_bound_14 : Prop := ∀ (W : BoundedLatticePairs) (K T : W.F), ConvexEquivariantParametrization K T → ∃ (u : W.Ω) (b n : ℕ) (a a' : Fin n → W.Ω), u ∉ K ∧ T = is_algebraic_of_mem_adjoin_1 (insert u K) ∧ 0 < b ∧ a ≠ 0 ∧ a' ≠ 0 ∧
  (∀ i, a i ∈ K ∧ a' i ∈ K) ∧ (∀ x, (W.s ^ b) x ∈ K ↔ x ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K ∧ ∀ V : W.V, Over ℂ V →
    V.valuation ((W.s ^ b) u) * sup_coordinate_valuation V ((W.s ^ b) ∘ a') * sup_coordinate_valuation V a ^ W.d ^ b = (V.valuation u * sup_coordinate_valuation V a') ^ W.d ^ b * sup_coordinate_valuation V ((W.s ^ b) ∘ a)
def ThetaDivisionTower : Prop := ∀ (W : BoundedLatticePairs) (O : W.V) (T : W.F), projective_point_field_condition h O → EquivariantAnalyticProjection T → auxiliary_matrix_minor O T 0 → total_degree_aeval_le_sq T = 0
def saturated_subfield_valuation_obstruction : Prop := ∀ (W : BoundedLatticePairs) (O : W.V) (K₀ K T : W.F), projective_point_field_condition h O → scale_step_condition K T → lattice_pair_relation H K₀ K → IsSaturated_1 O K₀ K → not_saturated_of_projection_lt O T → ¬ valuation_subring_index_condition K T
def valuation_rank_condition (n : ℕ) : Prop := ∀ (W : BoundedLatticePairs) (O : W.V) (K₀ T : W.F), projective_point_field_condition h O → EquivariantAnalyticProjection T → total_degree_aeval_le_sq T = n → lattice_pair_relation H K₀ T → IsSaturated_1 O K₀ T
def differential_regularity_6 : Prop := ∀ (W : BoundedLatticePairs) (O : W.V) (K' K T : W.F), projective_point_field_condition h O → ConvexEquivariantParametrization K' K → ConvexEquivariantParametrization K T → IsSaturated_1 O K' K → ¬ not_saturated_of_projection_lt O T
def analytic_section_polynomial_bound : Prop := saturated_subfield_valuation_obstruction H h → ∀ (W : BoundedLatticePairs) (O : W.V) (K' K T : W.F), (∀ n < total_degree_aeval_le_sq T, valuation_rank_condition H h n) → projective_point_field_condition h O → scale_step_condition K' K → valuation_subring_index_condition K' K →
  (∀ K₁ ≤ K, H W K₁ → K₁ ≤ K') → ConvexEquivariantParametrization K T → IsSaturated_1 O K' K → ¬ not_saturated_of_projection_lt O T

section join
variable {H h} (exists_kernel_vector_or_bounded_multiplier : filtration_even_theta_condition) {W : BoundedLatticePairs} {O : W.V} (o : point_set_condition O)
include exists_kernel_vector_or_bounded_multiplier
theorem exists_intermediate_projection_extension {K T : W.F} (k : EquivariantAnalyticProjection K) (t : EquivariantAnalyticProjection T) (l : K < T) : ∃ K', K ≤ K' ∧ scale_step_condition K' T := by
  obtain ⟨_, ⟨K', ⟨a, b, c⟩, rfl⟩, m⟩ := Set.exists_max_image (total_degree_aeval_le_sq '' {K' | EquivariantAnalyticProjection K' ∧ K ≤ K' ∧ K' < T}) id
    ((Set.finite_lt_nat (total_degree_aeval_le_sq T)).subset (by rintro _ ⟨x, ⟨a, -, c⟩, rfl⟩; exact (exists_kernel_vector_or_bounded_multiplier W x T a t).1 c)) ⟨_, K, ⟨k, le_rfl, l⟩, rfl⟩
  exact ⟨K', b, a, t, c, fun x p q r => (m _ ⟨x, ⟨p, b.trans q.le, r⟩, rfl⟩).not_gt ((exists_kernel_vector_or_bounded_multiplier W K' x a p).1 q)⟩
include o
theorem IsSaturated_1.trans {A B C : W.F} (b : EquivariantAnalyticProjection B) : IsSaturated_1 O A B → IsSaturated_1 O B C → IsSaturated_1 O A C := by
  rintro ⟨i, j, p, q, e⟩ ⟨j', k, q', r, e'⟩
  obtain rfl := ((exists_kernel_vector_or_bounded_multiplier W B B b b).2 O o).1.unique q q'
  exact ⟨i, k, p, r, by omega⟩
theorem IsSaturated_1.up {A B C : W.F} (a : EquivariantAnalyticProjection A) (b : EquivariantAnalyticProjection B) (c : EquivariantAnalyticProjection C) (norm_bound_operator_action : A ≤ B) (eval_eq_zero_of_aeval_eq_zero_of_indep : B ≤ C) : IsSaturated_1 O A C → IsSaturated_1 O B C := by
  rintro ⟨i, k, p, r, e⟩
  obtain ⟨j, q⟩ := ((exists_kernel_vector_or_bounded_multiplier W B B b b).2 O o).1.exists
  have := ((exists_kernel_vector_or_bounded_multiplier W A B a b).2 O o).2 norm_bound_operator_action i j p q
  have := ((exists_kernel_vector_or_bounded_multiplier W B C b c).2 O o).2 eval_eq_zero_of_aeval_eq_zero_of_indep j k q r
  exact ⟨j, k, q, r, by omega⟩
end join

theorem prime_specialization_of_uniformizer (exists_kernel_vector_or_bounded_multiplier : filtration_even_theta_condition) (bound_succ_of_transfer : lattice_pair_of_equivariant_projection H) (exists_ring_maps_with_nilpotent_images : valued_projection_condition H) (g : even_theta_relations_condition_5 H) (st : saturated_subfield_valuation_obstruction H h) (iterate_ack_six_le_ack_eight : differential_regularity_6 h) (hlo_149 : analytic_section_polynomial_bound H h) (n : ℕ) : valuation_rank_condition H h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro W O K₀ T cont_diff_at_smul_fderiv_apply t rfl ⟨com_109, le, h0, homogeneous_relation_matrix⟩
  by_cases u : not_saturated_of_projection_lt O T
  swap
  · simp only [not_saturated_of_projection_lt, not_forall, not_not] at u
    obtain ⟨K, k, l, s⟩ := u
    obtain ⟨K₁, q⟩ := bound_succ_of_transfer W K k
    exact ((ih _ ((exists_kernel_vector_or_bounded_multiplier W K T k t).1 l) W O K₁ K cont_diff_at_smul_fderiv_apply k rfl q).trans exists_kernel_vector_or_bounded_multiplier cont_diff_at_smul_fderiv_apply.1 k s).up exists_kernel_vector_or_bounded_multiplier cont_diff_at_smul_fderiv_apply.1 q.1 com_109 t
      (homogeneous_relation_matrix _ (q.2.1.trans l.le) q.2.2.1) le
  rcases le.eq_or_lt with rfl | lt
  · obtain ⟨j, q⟩ := ((exists_kernel_vector_or_bounded_multiplier W K₀ K₀ t t).2 O cont_diff_at_smul_fderiv_apply.1).1.exists
    exact ⟨j, j, q, q, rfl⟩
  obtain ⟨K, l, m⟩ := exists_intermediate_projection_extension exists_kernel_vector_or_bounded_multiplier com_109 t lt
  have q : lattice_pair_relation H K₀ K := ⟨com_109, l, h0, fun x a b => homogeneous_relation_matrix x (a.trans m.2.2.1.le) b⟩
  have s := ih _ ((exists_kernel_vector_or_bounded_multiplier W K T m.1 t).1 m.2.2.1) W O K₀ K cont_diff_at_smul_fderiv_apply m.1 rfl q
  have exists_congruent_lift_of_small_coordinates := g W K T m (st W O K₀ K T cont_diff_at_smul_fderiv_apply m q s u) fun x a b => (homogeneous_relation_matrix x a b).trans l
  rcases l.eq_or_lt with rfl | lt_one_of_mul_lt_1
  · exact absurd (homogeneous_relation_matrix T le_rfl (exists_ring_maps_with_nilpotent_images W _ T h0 exists_congruent_lift_of_small_coordinates)) lt.not_ge
  obtain ⟨K', l', m'⟩ := exists_intermediate_projection_extension exists_kernel_vector_or_bounded_multiplier com_109 m.1 lt_one_of_mul_lt_1
  have s' := s.up exists_kernel_vector_or_bounded_multiplier cont_diff_at_smul_fderiv_apply.1 com_109 m'.1 m.1 l' m'.2.2.1.le
  have hh : ∀ K₁ ≤ K, H W K₁ → K₁ ≤ K' := fun x a b => (q.2.2.2 x a b).trans l'
  by_cases r : valuation_subring_index_condition K' K
  · exact absurd u (hlo_149 st W O K' K T ih cont_diff_at_smul_fderiv_apply m' r hh exists_congruent_lift_of_small_coordinates s')
  · exact absurd u (iterate_ack_six_le_ack_eight W O K' K T cont_diff_at_smul_fderiv_apply (g W K' K m' r hh) exists_congruent_lift_of_small_coordinates s')

end Ana_100.W
