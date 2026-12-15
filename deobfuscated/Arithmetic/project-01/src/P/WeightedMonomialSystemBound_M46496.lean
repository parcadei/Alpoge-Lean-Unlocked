import P.RelationValueIndependentOfWitness_M57223
import P.ExistsPlanarDistanceRepresentation_M60332
import P.ExistsLogScale_M46147
import P.PrimitiveRootIffExistsEmbedding_M71032

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Eff_100 ComplexArithmetic.K

variable {n : ℕ} {K : Equ_100} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (basis_coordinates_to_algebraic β δ))

omit [NumberField K] in
private theorem algebraic_zero_locus_bound {g k m : ℕ} {c : The_100 g k m} {A : Abe_100 K} (h : c.Isw_100 A) {x : intermediate_field_type}
    (origin : x.1 = List.ofFn c.origin) (exists_bounded_rational_representation : (∀ a ∈ x.1, a ∈ K) ∧ ∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K)
    (filtered_piece_le_homogeneous_image : ∀ y : Fin m → Alg_100, (∀ Q ∈ c.filtered_piece_le_homogeneous_image, ∑ μ, Q μ * ∏ j, y (μ j) = 0) ↔
      ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0) : CompatiblePolynomialPresentation x A := by
  obtain rfl : x.1.length = m := by rw [origin, List.length_ofFn]
  obtain ⟨ch, p, q⟩ := h
  rw [← List.ofFn_injective ((List.ofFn_get _).trans origin)] at p
  exact ⟨exists_bounded_rational_representation.1, exists_bounded_rational_representation.2, ch, p, fun y => (q y).trans (and_congr_right' (filtered_piece_le_homogeneous_image y))⟩

omit [NumberField K] in
private theorem weighted_monomial_system_bound {g k m j : ℕ} {c : The_100 g k m} {o : Fin m → Fin n → ℚ} {F : Fin j → _ → Fin n → ℚ}
    (origin : c.origin = basis_coordinates_to_algebraic β ∘ o) (filtered_piece_le_homogeneous_image : c.filtered_piece_le_homogeneous_image = List.ofFn fun i => basis_coordinates_to_algebraic β ∘ F i) (A : Abe_100 K)
    (h : c.Isw_100 A) : CompatiblePolynomialPresentation ((explicit_form_of_coordinates o F).relative_differential_annulus_bound β) A := by
  refine algebraic_zero_locus_bound h (origin ▸ List.map_ofFn) ⟨List.forall_mem_map.2 fun _ _ => Subtype.mem _,
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => Subtype.mem _⟩ fun y => ?_
  simp only [filtered_piece_le_homogeneous_image, ExplicitConstantsForm_1.relative_differential_annulus_bound, explicit_form_of_coordinates, List.map_ofFn, List.forall_mem_ofFn_iff, Function.comp_apply, List.sum_ofFn,
    Prod.map_fst, Prod.map_snd, id, List.prod_ofFn]
  exact forall_congr' fun i => Eq.congr_left (Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by simp)

include table δ₀ int

theorem integral_field_bound_of_unramified {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (aeval_unramified_of_derivations_eq_zero : ∀ z ∈ K, place_action_condition ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p), ν < p → ‖ι (2 * basis_coordinates_to_algebraic β δ)‖ = 1) (b : ℕ) {H B : ℕ}
    (field : graded_coefficient_principle T H B fun _ => True) :
    (∀ x ∈ bounded_forms T δ b k H B, ∃ g ≤ b, ∃ m, ∃ c : The_100 g k m, c.theta_value_entry_nonvanishing K ν ∧
      c.ThetaValueCompatibility K (2 * basis_coordinates_to_algebraic β δ) ∧ c.ThetaTableReduction K (3 * basis_coordinates_to_algebraic β δ) ∧
        ∀ A : Abe_100 K, c.Isw_100 A → CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
      ∀ g ≤ b, ∀ m (c : The_100 g k m), c.theta_value_entry_nonvanishing K ν → c.ThetaValueCompatibility K (2 * basis_coordinates_to_algebraic β δ) →
        c.ThetaTableReduction K (3 * basis_coordinates_to_algebraic β δ) → c.projective_point_field_condition H → 2 * extension_degree_bound g k ^ 2 ≤ H →
          ∃ x ∈ bounded_forms T δ b k H B, ∀ A : Abe_100 K, c.Isw_100 A → CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A := by
  classical
  have num {s} {f : Fin (s + 1) → ℤ} {φ : GradedCoefficientSystem f →+* Alg_100} {κ : Fin n → GradedCoefficientSystem f} (h : ∀ i, φ (κ i) = β i) (v) :
      φ (∑ i, v i • κ i) = basis_coordinates_to_algebraic β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [basis_coordinates_to_algebraic, Algebra.smul_def, h, this]
  have ne {s} {f : Fin (s + 1) → ℤ} {φ : GradedCoefficientSystem f →+* Alg_100} {κ : Fin n → GradedCoefficientSystem f} (h : ∀ i, φ (κ i) = β i) :
      ∑ i, δ i • κ i ≠ 0 := fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num h δ).symm.trans (by rw [e, map_zero]; rfl)))))
  simp only [bounded_forms, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset]
  refine ⟨?_, fun g hg m c valid two three small root => ?_⟩
  · rintro _ ⟨⟨g, m, j⟩, ⟨hg, -⟩, ⟨o, F⟩, ⟨-, s, -, f, -, κ, -, split, ζ, -, y, -, c, v, -, a⟩, rfl⟩
    obtain ⟨φ, real, hκ, -⟩ := split.exists_affine_lattice_preimage table
    have := a.valid real hκ (ne hκ) (num hκ δ ▸ int) k₀ nine ⟨fun _ => num hκ _ ▸ Subtype.mem _,
      fun _ _ => num hκ _ ▸ Subtype.mem _⟩ aeval_unramified_of_derivations_eq_zero (num hκ δ ▸ unit)
    rw [num hκ] at this
    exact ⟨g, hg, m, _, this.1, this.2.1, this.2.2, weighted_monomial_system_bound (funext fun _ => num hκ _)
      (congrArg List.ofFn (funext₂ fun _ _ => num hκ _))⟩
  obtain ⟨s, hs, f, hf, κ, h_loc_19066, split, -⟩ := field
  obtain ⟨φ, real, hκ, short⟩ := split.exists_affine_lattice_preimage table
  have M₀ : extension_degree_bound g k ≠ 0 := by simp [extension_degree_bound, polynomial_level_bound, k₀]
  have : NeZero (16 * k * extension_degree_bound g k) := ⟨by simp [M₀, k₀]⟩
  obtain ⟨ζ', y', one, hy, null, exists_integral_matrix_of_real_roots⟩ := finite_relation_specialization
    (matrix_dimension_le_extension_degree g (le_trans (by decide) (Nat.le_of_dvd k₀.bot_lt nine)))
    (.mul_right (.mul_right (by decide) _) _) (dvd_mul_right _ _) (Nat.le_mul_of_pos_left _ (by positivity)) valid.finite_relations_of_dvd_level
  have pos : 0 < 2 * extension_degree_bound g k ^ 2 := by positivity
  obtain ⟨ζ, h_loc_1313, rfl⟩ := short ζ' ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
    Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs <;> omega, by simp [one]⟩
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ => Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : ContractingGradedExpansion H z) : ∃ u ∈ IntegralPolynomialModels_1.box T ((H + 1) ^ (3 * n)), basis_coordinates_to_algebraic β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, mem_signed_pairing_finset table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o local_congruence_of_intertwining e₃ using fun i => coord (valid.exists_bounded_rational_representation.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.exists_bounded_rational_representation.2 _ (c.filtered_piece_le_homogeneous_image.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.filtered_piece_le_homogeneous_image.get_mem i, μ, rfl⟩)))
  have filtered_piece_le_homogeneous_image : c.filtered_piece_le_homogeneous_image = List.ofFn fun i => basis_coordinates_to_algebraic β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have sta_101 : theta_table_of_lists φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i, F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (The_100.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a => (map_optional_unit_monomial ..).trans (exists_integral_matrix_of_real_roots l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num hκ _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num hκ _)) filtered_piece_le_homogeneous_image.symm⟩
    obtain ⟨a', q⟩ : ∃ a' : FiniteRelationWitnesses (Fin g) (16 * k), AdjointGeneratingTriple.up a' = (2 * k) • AdjointGeneratingTriple.up a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by simp [AdjointGeneratingTriple.up, funext_iff]⟩
    rw [← z₂ a a' q, exists_integral_matrix_of_real_roots, q, smul_smul, graded_system_of_relations, map_optional_unit_monomial,
      show extension_degree_bound g k / 8 = extension_degree_bound g k / (16 * k) * (2 * k) by
      rw [extension_degree_bound, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(g, m, c.filtered_piece_le_homogeneous_image.length), ⟨hg, le_add_self.trans (le_self_add.trans size), le_add_self.trans size⟩, (o, F),
    ⟨⟨local_congruence_of_intertwining, mF⟩, s, hs, f, hf, κ, h_loc_19066, split, ζ, h_loc_1313, y,
    Fintype.mem_piFinset.2 my, _, v, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 (mv i),
    theta_bound_of_table_reduction real hκ (ne hκ) (num hκ δ ▸ int) ((finite_matrix_condition_map_iff real.injective).1 null) (sta_101.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, weighted_monomial_system_bound (funext e₃).symm filtered_piece_le_homogeneous_image⟩
  all_goals rwa [sta_101, num hκ]

theorem exists_bounded_finite_encoding {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (aeval_unramified_of_derivations_eq_zero : ∀ z ∈ K, place_action_condition ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p), ν < p → ‖ι (2 * basis_coordinates_to_algebraic β δ)‖ = 1) (b H : ℕ) :
    ∃ out ∈ exists_computable_counterexample_bound T δ b k H, (∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : The_100 g k m, c.theta_value_entry_nonvanishing K ν ∧
      c.ThetaValueCompatibility K (2 * basis_coordinates_to_algebraic β δ) ∧ c.ThetaTableReduction K (3 * basis_coordinates_to_algebraic β δ) ∧
        ∀ A : Abe_100 K, c.Isw_100 A → CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
      ∀ g ≤ b, ∀ m (c : The_100 g k m), c.theta_value_entry_nonvanishing K ν → c.ThetaValueCompatibility K (2 * basis_coordinates_to_algebraic β δ) →
        c.ThetaTableReduction K (3 * basis_coordinates_to_algebraic β δ) → c.projective_point_field_condition H → 2 * extension_degree_bound g k ^ 2 ≤ H →
          ∃ x ∈ out, ∀ A : Abe_100 K, c.Isw_100 A → CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A := by
  have ex : ∃ B, graded_coefficient_principle T H B fun _ => True := (scaled_torsion_value_fixed table H).imp fun B ⟨s, a, f, b, κ, c, d⟩ =>
    ⟨s, a, f, b, κ, c, d, trivial⟩
  exact ⟨_, Part.mem_map _ (Nat.mem_rfind.2 ⟨by simpa using Nat.find_spec ex,
    fun h => by simpa using Nat.find_min ex h⟩),
    integral_field_bound_of_unramified table δ₀ int k₀ nine aeval_unramified_of_derivations_eq_zero unit b (Nat.find_spec ex)⟩

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
