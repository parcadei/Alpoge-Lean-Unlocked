import P.StageBoundMono_M44305
import P.NormKroneckerEqMul_M86732
import P.ExistsFixedTripotentOfIdempotent_M84990
import P.AdjointConjugateBracketCoordinates_M72079
import P.BlockMemLieAlgebraIff_M81612
import P.AevalPreservesCongruence_M13995

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.PolynomialCoefficientBounds
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.RationalBoxApproximation Set
open ArithmeticMatrix.ZeroFreePolydisc (BoundedCoefficientFamily characters_agree_on_domain is_form_linear_combination)
open PolynomialMethods.B.FiniteRelationWitnesses (OrthogonalParitySystem NoetherianSetSystem finite_growth_condition)
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data polynomial_family_on)
open SiegelGeometry.F (exists_nsmul_mem_lattice_span)
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ : complex_coordinate_condition n ℂ} {Γ Γ' N : Subgroup (matrix_transformation_group n)} {γ : matrix_transformation_group n} {k k' a a' b b' δ δ' i R : ℕ} {χ χ' : complex_coordinate_condition n ℚ}
  {f f' : DifferentialGeneratingSystem D μ₀ → ℂ} {B B' : DifferentialGeneratingSystem D μ₀} {V : Set (complex_coordinate_condition n ℂ)}

theorem finite_bound_reparametrize {A : Type} {C S : Set A → Prop} {K K' : ℕ → Set A → Prop} {F F' : ℕ → ℕ} (φ ψ : ℕ → ℕ)
    (a : ∀ δ δ' V, φ δ ≤ δ' → K δ V → K' δ' V) (b : ∀ δ V, K' δ V → K (ψ δ) V) (l : ∀ x, x ≤ φ x) (h : finite_growth_condition C S K F)
    (m : ∀ δ, φ (F (ψ δ)) ≤ F' δ) : finite_growth_condition C S K' F' := fun V v => ⟨(h V v).1.elim fun δ k => ⟨_, a δ _ V le_rfl k⟩, fun δ k =>
  have := (h V v).2 _ (b δ V k)
  ⟨this.1, this.2.1.trans ((l _).trans (m δ)), fun W o => (this.2.2 W o).imp fun Z z => ⟨a _ _ Z (m δ) z.1, z.2⟩⟩⟩
theorem theta_polynomial_condition_7 {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) : polynomial_family_on X (SiegelGeometry.F.exists_valuation_comparison_family θ) := fun 𝒞 ne cl => by
  obtain ⟨_, ⟨W, w, rfl⟩, m⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
    ((fun W => ⨅ x ∈ W, RingHom.ker (MvPolynomial.eval (θ x))) '' 𝒞) (ne.image _)
  refine ⟨W, w, fun Y y l x u => by_contra fun z => ?_⟩
  obtain ⟨_, ⟨_, P, -, -, rfl⟩, p, q⟩ := (saturation_of_divisor_data.1 (cl Y y)).2 x ((saturation_of_divisor_data.1 (cl W w)).1 u) z
  refine m _ ⟨Y, y, rfl⟩ (lt_of_le_not_ge (biInf_mono l) fun e => p ?_)
  exact (e.trans (biInf_le _ u)) (by simpa only [Submodule.mem_iInf, RingHom.mem_ker] using q)
def arithmetic_subgroup_polynomial_family : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ Γ, is_arithmetic_subgroup D μ₀ Γ → polynomial_family_on (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ)
theorem polynomial_condition_of_exp_action (mu : is_admissible_matrix.matrix_submodule_hypothesis) (bounded_aeval_int : absolute_value_hypothesis) (emb : tagged_matrix_analytic_condition) (grp : even_theta_relations_condition_5) (homogeneous_pullback_vanishing : archimedean_polynomial_condition) (aut : zilber_pink_height_bound_13) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) : arithmetic_subgroup_polynomial_family := fun n D μ₀ p Γ a => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := norm_kronecker_eq_mul (norm_kronecker_eq_mul (grp n D μ₀ p g r B 𝔲 e) (homogeneous_pullback_vanishing g)) (mu g)
  obtain ⟨⟨⟨Γ₀, gp⟩, homogeneous_pullback_vanishing⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.auxiliary_polynomial_substitution_1.1
  obtain ⟨_, θ, _, bs⟩ := bounded_aeval_int B.D _ (mul_pos three_pos M0) (dvd_mul_right 3 M)
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a gp.1
  exact fun 𝒞 ne cl => (exists_ring_model_of_galois_rat_func aut zero_free_polydisc_iff_ring_bifiltration p gp.1 b (l.trans inf_le_right) nm).polynomial_family_transfer (fun 𝒞 ne cl => theta_polynomial_condition_7 _ _ 𝒞 ne fun Y y =>
    homogeneous_pullback_vanishing r 𝔲 𝒟 (dvd_mul_right 3 M) B _ _ _ bs n D μ₀ e Γ₀ p gp Y (cl Y y)) 𝒞 ne fun Y y =>
      (((exists_ring_model_of_galois_rat_func aut zero_free_polydisc_iff_ring_bifiltration p a b (l.trans inf_le_left) nm).cl Y).1 (cl Y y)).1

def finite_feature_condition (a b : ℕ) (χ : complex_coordinate_condition n ℚ) : Prop := ∀ i, (χ i).den ∣ a ∧ |χ i| ≤ b
def WeightedIrreducibilityBounds (Γ : Subgroup (matrix_transformation_group n)) (a b : ℕ) (f : DifferentialGeneratingSystem D μ₀ → ℂ) : Prop :=
  ∃ k ≤ b, ∃ χ, f ∈ Submodule.span ℂ {F | ∃ χ', IsForm_1 D μ₀ Γ k χ' F ∧ characters_agree_on_domain D χ' χ ∧ finite_feature_condition a b χ'}
variable (D μ₀ Γ δ) in
def complex_function_space : Set (complex_coordinate_condition n ℂ → ℂ) := {F | ∃ f : DifferentialGeneratingSystem D μ₀ → ℂ, WeightedIrreducibilityBounds Γ δ.factorial δ f ∧ ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → (F μ = 0 ↔ f B = 0)}
variable (D μ₀ Γ δ) in
def K : Set (complex_coordinate_condition n ℂ) → Prop := SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (complex_function_space D μ₀ Γ δ)
theorem faithful_killing_representation (q : ℚ) : (q.num.natAbs : ℚ) = |q| * q.den := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
theorem number_field_extension_of_idempotents (h : ArithmeticAlgebra.HeightAxioms δ χ) : finite_feature_condition δ.factorial δ χ := fun i => ⟨Nat.dvd_factorial (χ i).den_pos (h i).2,
  ((le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.2 (χ i).den_pos)).trans_eq (faithful_killing_representation _).symm).trans (Nat.cast_le.2 (h i).1)⟩
theorem finite_feature_condition.ht (h : finite_feature_condition δ.factorial δ χ) (l : (δ + 1).factorial ≤ δ') : ArithmeticAlgebra.HeightAxioms δ' χ := fun i =>
  have d := Nat.le_of_dvd δ.factorial_pos (h i).1
  ⟨(Nat.cast_le (α := ℚ).1 ((faithful_killing_representation _).trans_le ((mul_le_mul (h i).2 (Nat.cast_le.2 d) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (Nat.cast_mul _ _).symm))).trans ((Nat.mul_le_mul_right _ δ.le_succ).trans l), d.trans ((Nat.factorial_le δ.le_succ).trans l)⟩
theorem WeightedIrreducibilityBounds.mono (h : WeightedIrreducibilityBounds Γ a b f) (d : a ∣ a') (l : b ≤ b') : WeightedIrreducibilityBounds Γ a' b' f :=
  let ⟨k, u, χ, s⟩ := h
  ⟨k, u.trans l, χ, Submodule.span_mono (by exact fun _ ⟨χ', x, y, z⟩ => ⟨χ', x, y, fun i => ⟨(z i).1.trans d, (z i).2.trans (Nat.cast_le.2 l)⟩⟩) s⟩
theorem WeightedIrreducibilityBounds.map (s : WeightedIrreducibilityBounds Γ a b f) (L : (DifferentialGeneratingSystem D μ₀ → ℂ) →ₗ[ℂ] (DifferentialGeneratingSystem D μ₀ → ℂ)) (h : ∀ k χ F, IsForm_1 D μ₀ Γ k χ F → IsForm_1 D μ₀ Γ' k χ (L F)) :
    WeightedIrreducibilityBounds Γ' a b (L f) :=
  let ⟨k, u, χ, s⟩ := s
  ⟨k, u, χ, Submodule.mem_comap.1 (Submodule.span_le.2 (by exact fun _ ⟨χ', x, y⟩ => Submodule.subset_span ⟨χ', h _ _ _ x, y⟩) s)⟩
theorem is_form_mul (g : IsForm_1 D μ₀ Γ k χ f) (g' : IsForm_1 D μ₀ Γ k' χ' f') : IsForm_1 D μ₀ Γ (k + k') (χ + χ') (f * f') :=
  have s := (ZeroFreePolydisc.rational_section_of_holomorphic (ZeroFreePolydisc.holomorphic_of_is_form g)).mul (ZeroFreePolydisc.rational_section_of_holomorphic (ZeroFreePolydisc.holomorphic_of_is_form g'))
  ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun γ c μ B v => congrArg₂ (· * ·) (g.inv γ c μ B v) (g'.inv γ c μ B v),
    fun t u μ B v => s.index t u B ⟨μ, v⟩, fun μ B v =>
      let ⟨_, c⟩ := g.bdd μ B v; let ⟨_, c'⟩ := g'.bdd μ B v; ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩⟩
theorem WeightedIrreducibilityBounds.mul (h : WeightedIrreducibilityBounds Γ a b f) (h' : WeightedIrreducibilityBounds Γ a b' f') : WeightedIrreducibilityBounds Γ a (b + b') (f * f') := by
  obtain ⟨k, u, χ, s⟩ := h
  obtain ⟨k', u', χ', s'⟩ := h'
  refine ⟨k + k', add_le_add u u', χ + χ', Submodule.span_mono ?_ ((Submodule.span_mul_span _ _ _).le (Submodule.mul_mem_mul s s'))⟩
  rintro _ ⟨F, ⟨ψ, x, y, z⟩, F', ⟨ψ', x', y', z'⟩, rfl⟩
  exact ⟨_, is_form_mul x x', fun t v => by rw [add_dotProduct, add_dotProduct, y t v, y' t v], fun i =>
    ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (z i).1 (z' i).1), (abs_add_le _ _).trans ((add_le_add (z i).2 (z' i).2).trans_eq
      (Nat.cast_add _ _).symm)⟩⟩
theorem weighted_irreducibility_sub_one : WeightedIrreducibilityBounds Γ a 0 (1 : DifferentialGeneratingSystem D μ₀ → ℂ) :=
  have s := ZeroFreePolydisc.FilteredRationalSection.c (D := D) (μ₀ := μ₀) 1
  ⟨0, le_rfl, 0, Submodule.subset_span ⟨0, ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun _ _ _ _ _ => rfl, fun t u μ B v => s.index t u B ⟨μ, v⟩,
    fun _ _ _ => ⟨_, fun _ _ => (le_rfl : ‖(1 : ℂ)‖ ≤ _)⟩⟩, fun _ _ => rfl, fun _ => ⟨one_dvd _, by simp⟩⟩⟩
theorem weighted_irreducibility_prod {ι : Type} (s : Finset ι) {f : ι → DifferentialGeneratingSystem D μ₀ → ℂ} (h : ∀ i, WeightedIrreducibilityBounds Γ a b (f i)) : WeightedIrreducibilityBounds Γ a (s.card * b) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using weighted_irreducibility_sub_one
  | cons i s n e => rw [Finset.card_cons, Finset.prod_cons, add_one_mul, add_comm]; exact (h i).mul e
theorem WeightedIrreducibilityBounds.exists_approx_of_decomposition_invariant (h : WeightedIrreducibilityBounds Γ a b f) : ∃ k ≤ b, ∃ (s : Finset (complex_coordinate_condition n ℚ)) (g : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ),
    (∀ χ ∈ s, finite_feature_condition a b χ ∧ IsForm_1 D μ₀ Γ k χ (g χ) ∧ ∀ χ' ∈ s, characters_agree_on_domain D χ χ') ∧ ∀ B, f B = ∑ χ ∈ s, g χ B := by
  classical
  obtain ⟨k, u, χ, h⟩ := h
  obtain ⟨m, c, F, rfl⟩ := Submodule.mem_span_set'.1 h
  choose ψ x y z using fun j => (F j).2
  refine ⟨k, u, Finset.univ.image ψ, fun χ B => ∑ j with ψ j = χ, (c j • (F j).1) B, fun χ v => ⟨?_, transpose_mul_block_diagonal _ fun j w => ?_, fun χ' v' t w => ?_⟩,
    fun B => (Finset.sum_apply _ _ _).trans (Finset.sum_fiberwise_of_maps_to (fun j w => Finset.mem_image_of_mem _ w) _).symm⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    exact z j
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 w
    simpa using is_form_linear_combination (x j) (x j) (c j) 0
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 v'
    exact (y j t w).trans (y j' t w).symm
theorem finite_forms_subset_complex_function_space : ArithmeticAlgebra.bounded_degree_functions_1 D μ₀ Γ δ ⊆ complex_function_space D μ₀ Γ δ := fun _ ⟨k, u, s, g, x, y⟩ =>
  ⟨∑ χ ∈ s, g χ, ⟨k, u, s.eq_empty_or_nonempty.elim (fun e => ⟨0, by rw [e]; exact zero_mem _⟩) fun ⟨χ, v⟩ =>
    ⟨χ, sum_mem fun χ' w => Submodule.subset_span ⟨χ', (x χ' w).2.1, (x χ' w).2.2 χ v, number_field_extension_of_idempotents (x χ' w).1⟩⟩⟩,
      fun μ B v => (y μ B v).trans (by rw [Finset.sum_apply])⟩
theorem complex_function_space_subset_higher_forms (l : (δ + 1).factorial ≤ δ') : complex_function_space D μ₀ Γ δ ⊆ ArithmeticAlgebra.bounded_degree_functions_1 D μ₀ Γ δ' := fun _ ⟨_, h, y⟩ =>
  let ⟨k, u, s, g, x, e⟩ := h.exists_approx_of_decomposition_invariant
  ⟨k, u.trans (δ.le_succ.trans ((Nat.self_le_factorial _).trans l)), s, g, fun χ v => ⟨(x χ v).1.ht l, (x χ v).2⟩,
    fun μ B v => (y μ B v).trans (by rw [e])⟩
theorem complex_function_space_mono (l : δ ≤ δ') : complex_function_space D μ₀ Γ δ ⊆ complex_function_space D μ₀ Γ δ' := fun _ ⟨f, h, y⟩ => ⟨f, h.mono (Nat.factorial_dvd_factorial l) l, y⟩
theorem function_space_subset_filtered_piece : complex_function_space D μ₀ Γ δ ⊆ filtered_piece_le_homogeneous_image D μ₀ Γ := fun _ h =>
  let ⟨k, _, s, g, x, y⟩ := complex_function_space_subset_higher_forms le_rfl h; ⟨k, s, g, fun χ v => (x χ v).2, y⟩
theorem exists_function_space_degree {F} (h : F ∈ filtered_piece_le_homogeneous_image D μ₀ Γ) : ∃ δ, F ∈ complex_function_space D μ₀ Γ δ := by
  obtain ⟨k, s, g, x, y⟩ := h
  obtain ⟨m, z⟩ := (((s ×ˢ Finset.univ).image fun p : _ × Fin n => max (p.1 p.2).num.natAbs (p.1 p.2).den).finite_toSet).bddAbove
  exact ⟨max k m, finite_forms_subset_complex_function_space ⟨k, le_max_left _ _, s, g, fun χ v => ⟨fun i => max_le_iff.1 ((z (Finset.mem_image_of_mem _
    (Finset.mk_mem_product v (Finset.mem_univ i)))).trans (le_max_right _ _)), x χ v⟩, y⟩⟩
theorem matrix_reduction_of_auxiliary_bounds (h : polynomial_family_on (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ)) : OrthogonalParitySystem (SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ)) (K D μ₀ Γ) := by
  refine ⟨fun ⟨T, t, e⟩ => ⟨T, t.trans function_space_subset_filtered_piece, e⟩, ?_, fun l ⟨T, t, e⟩ => ⟨T, t.trans (complex_function_space_mono l), e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ : ℕ => {μ ∈ prime_quotient_substitution_relations D μ₀ | ∀ F ∈ T ∩ complex_function_space D μ₀ Γ δ, F μ = 0}) (range_nonempty _) (by
    rintro _ ⟨δ, rfl⟩
    exact ⟨_, inter_subset_left.trans t, rfl⟩)
  refine ⟨δ, _, inter_subset_right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := exists_function_space_degree (t b)
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, complex_function_space_mono (le_max_left _ _) b.2⟩⟩) a).2 f ⟨b, complex_function_space_mono (le_max_right _ _) z⟩

def aeval_preserves_congruence (γ : matrix_transformation_group n) : DifferentialGeneratingSystem D μ₀ → DifferentialGeneratingSystem D μ₀ := ZeroFreePolydisc.aeval_preserves_congruence (exists_congruent_lift_of_small_coordinates ℂ γ⁻¹)
theorem paired_matrix_action_mul (γ β : matrix_transformation_group n) (B : DifferentialGeneratingSystem D μ₀) : aeval_preserves_congruence (γ * β) B = aeval_preserves_congruence γ (aeval_preserves_congruence β B) := by
  rw [aeval_preserves_congruence, _root_.mul_inv_rev, lift_mul_eq_lift_add]; exact (ZeroFreePolydisc.paired_matrix_action_mul _ _).symm
theorem form_invariant_under_group_action (h : IsForm_1 D μ₀ Γ k χ f) (u : γ ∈ Γ) (v : IntegralDifferentialBasis D μ₀ μ B) : f (aeval_preserves_congruence γ B) = f B := h.inv _ (inv_mem u) μ B v
variable (c : BoundedCoefficientFamily D μ₀)
def H : Subgroup (matrix_transformation_group n) where
  carrier := {γ | InvariantTensorStabilizer D μ₀ γ}
  mul_mem' := fun {γ β} u v => show real_matrix_condition D μ₀ _ by rw [lift_mul_eq_lift_add]; exact (c.grp _ _ u v).1
  one_mem' := show real_matrix_condition D μ₀ _ by rw [matrix_lift_one]; exact ⟨by simp, by simp, by simp, by simp⟩
  inv_mem' := fun {γ} u => show real_matrix_condition D μ₀ _ by rw [← inv_eq_right_inv (lift_mul_inv_and_inv_mul γ).1]; exact (c.grp _ _ u u).2
variable {c}
theorem exists_fraction_of_adjoin_eq (h : γ ∈ H c) (v : IntegralDifferentialBasis D μ₀ μ B) : IntegralDifferentialBasis D μ₀ (ac γ μ) (aeval_preserves_congruence γ B) := InvariantTensorStabilizer.exists_fraction_of_adjoin_eq (inv_mem h :) v
theorem is_form_comp_of_conjugate_mem (h : γ ∈ H c) (m : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) (a : IsForm_1 D μ₀ Γ k χ f) : IsForm_1 D μ₀ Γ' k χ (f ∘ aeval_preserves_congruence γ) :=
  ⟨a.holo.comp (fun B _ => (ZeroFreePolydisc.analytic_at_const_mul_vec _ B).analyticWithinAt) fun _ ⟨_, v⟩ => ⟨_, exists_fraction_of_adjoin_eq h v⟩,
    fun _ _ v g d => (congrArg (f · * _) (ZeroFreePolydisc.integral_bound_aeval_compatibility _)).trans (a.wt _ _ (exists_fraction_of_adjoin_eq h v) g d),
    fun β u _ B v => (congrArg f (show aeval_preserves_congruence γ (aeval_preserves_congruence β⁻¹ B) = aeval_preserves_congruence (γ * β⁻¹ * γ⁻¹) (aeval_preserves_congruence γ B) by
      rw [← paired_matrix_action_mul, ← paired_matrix_action_mul, inv_mul_cancel_right])).trans (form_invariant_under_group_action a (m _ (inv_mem u)) (exists_fraction_of_adjoin_eq h v)),
    fun s u _ B v => (congrArg f ((ZeroFreePolydisc.paired_matrix_action_mul _ _).trans ((congrArg (ZeroFreePolydisc.aeval_preserves_congruence · B) (InvariantTensorStabilizer.exists_fixed_tripotent_of_idempotent (inv_mem h :) u).symm).trans
      (ZeroFreePolydisc.paired_matrix_action_mul _ _).symm))).trans (a.index s u _ _ (exists_fraction_of_adjoin_eq h v)),
    fun μ B v => (a.bdd μ B v).imp fun _ e b t => (congrArg (‖f ·‖) ((ZeroFreePolydisc.paired_matrix_action_mul _ _).trans (congrArg (ZeroFreePolydisc.aeval_preserves_congruence · B) (by
      rw [← real_matrix_map_complex]; exact (Matrix.map_mul (f := ofRealHom)).symm)))).trans_le (e _ (c.grp _ _ t (inv_mem h :)).1)⟩
variable (c)
include c
theorem exists_separating_basis_polynomial : K D μ₀ Γ δ V ↔ V ⊆ prime_quotient_substitution_relations D μ₀ ∧ ∀ y B, IntegralDifferentialBasis D μ₀ y B → y ∉ V → ∃ f : DifferentialGeneratingSystem D μ₀ → ℂ, WeightedIrreducibilityBounds Γ δ.factorial δ f ∧ f B ≠ 0 ∧
    ∀ x ∈ V, ∀ B', IntegralDifferentialBasis D μ₀ x B' → f B' = 0 := by
  classical
  refine saturation_of_divisor_data.trans (and_congr_right fun _ => ⟨fun h y B v z => ?_, fun h y u z => ?_⟩)
  · obtain ⟨F, ⟨f, s, e⟩, p, q⟩ := h y v.1 z
    exact ⟨f, s, mt (e y B v).2 p, fun x u B' w => (e x B' w).1 (q x u)⟩
  obtain ⟨B, v⟩ := c.ex y u
  obtain ⟨f, s, p, q⟩ := h y B v z
  obtain ⟨k, -, t, g, x, e⟩ := s.exists_approx_of_decomposition_invariant
  refine ⟨fun μ => if ∀ B, IntegralDifferentialBasis D μ₀ μ B → f B = 0 then 0 else 1, ⟨f, s, fun μ B u => ⟨fun e => by_contra fun z =>
    one_ne_zero ((if_neg fun y => z (y B u)).symm.trans e), fun z => if_pos fun B' u' => ?_⟩⟩,
    (if_neg fun y => p (y B v)).trans_ne one_ne_zero, fun x u => if_pos (q x u)⟩
  obtain ⟨w, d, rfl⟩ := c.two μ B' B u' u
  rw [e, ← Finset.sum_congr rfl fun χ v => (x χ v).2.1.wt μ B' u' w d, ← Finset.sum_mul]
  exact mul_eq_zero_of_left ((e _).symm.trans z) _
theorem exi_104 (a : is_arithmetic_subgroup D μ₀ Γ) (h : SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) V) : exists_nsmul_mem_lattice_span ac Γ V ⊆ V :=
  fun _ ⟨_, u, x, v, e⟩ => (c.exists_bounded_galois_extension a h).le ⟨x, v, e ▸ map_sub_sum_zsmul u x⟩
omit c in
theorem exists_uniform_integral_span_bound (h : ArithmeticAlgebra.sta_100 D μ₀ Γ i) : is_arithmetic_subgroup D μ₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (nm : ∀ γ ∈ H c, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N)
include nm
theorem invariant_condition_image (h : γ ∈ H c) (v : K D μ₀ N δ V) : K D μ₀ N δ (ac γ '' V) := by
  rw [exists_separating_basis_polynomial c] at v ⊢
  refine ⟨forall_mem_image.2 fun x u => InvariantTensorStabilizer.pow_mul_mem_of_span_mul_le h (v.1 u), fun y B w z => ?_⟩
  obtain ⟨f, s, p, q⟩ := v.2 _ _ (exists_fraction_of_adjoin_eq (inv_mem h) w) fun u => z ⟨_, u, ac_inv_ac_cancel γ⁻¹ y⟩
  exact ⟨_, s.map (LinearMap.funLeft ℂ ℂ (aeval_preserves_congruence γ⁻¹)) fun _ _ _ => is_form_comp_of_conjugate_mem (inv_mem h) (nm _ (inv_mem h)), p,
    forall_mem_image.2 fun x u B' w => q x u _ (ac_inv_ac_cancel γ x ▸ exists_fraction_of_adjoin_eq (inv_mem h) w)⟩
theorem level_change_degree_bound (h : ArithmeticAlgebra.sta_100 D μ₀ N i) (l : Γ ≤ H c) (v : K D μ₀ N δ V) : K D μ₀ Γ (i ^ 2 * δ) (exists_nsmul_mem_lattice_span ac Γ V) := by
  have exists_uniform_adjoint_residual_bound := exi_104 c (exists_uniform_integral_span_bound h) (v.imp fun T t => ⟨t.1.trans function_space_subset_filtered_piece, t.2⟩)
  obtain ⟨-, S, s1, s2⟩ := h
  obtain ⟨Q, _, o, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := PolynomialMethods.B.rational_matrix_point_condition.exists_theta_addition_numerator (Λ := Γ) fun γ u => s2 γ (l u)
  replace def_101 := def_101.trans s1
  refine (exists_separating_basis_polynomial c).2 ⟨fun _ ⟨γ, u, x, w, e⟩ => e ▸ InvariantTensorStabilizer.pow_mul_mem_of_span_mul_le (l u) (((exists_separating_basis_polynomial c).1 v).1 w), fun y B w z => ?_⟩
  choose f f1 f2 map_ring_bifiltration_exp_mul_exp using fun q => ((exists_separating_basis_polynomial c).1 (invariant_condition_image c nm (l (inv_mem (ist_100 q))) v)).2 y B w fun ⟨x, u, e⟩ =>
    z ⟨_, inv_mem (ist_100 q), x, u, e.symm⟩
  have h1 := weighted_irreducibility_prod Finset.univ f1
  have h2 : (∏ q, f q) B ≠ 0 := (Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => f2 q)
  have h3 : ∀ γ ∈ Γ, ∀ x ∈ V, ∀ B', IntegralDifferentialBasis D μ₀ (ac γ x) B' → (∏ q, f q) B' = 0 := fun γ u x t B' w =>
    (matrix_criterion_of_valuation_reduction γ u).1.elim fun q d => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      (map_ring_bifiltration_exp_mul_exp q _ ⟨_, exists_uniform_adjoint_residual_bound ⟨_, d, x, t, rfl⟩, by rw [action_mul, ac_inv_ac_cancel]⟩ B' w))
  generalize ∏ q, f q = g at h1 h2 h3
  obtain ⟨q₀, d⟩ := (matrix_criterion_of_valuation_reduction 1 (one_mem _)).1
  rw [mul_one] at d
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ : ∃ j < Fintype.card Q, ∑ q, g (aeval_preserves_congruence (o q) B) ^ (j + 1) ≠ 0 := by_contra fun e => h2 (by
    obtain ⟨_, -, t, g', x, y⟩ := h1.exists_approx_of_decomposition_invariant
    rw [y, ← Finset.sum_congr rfl fun χ u => form_invariant_under_group_action (x χ u).2.1 d w, ← y]
    exact PolynomialMethods.B.rational_matrix_point_condition.dot_product_pos_of_intertwining (fun q => g (aeval_preserves_congruence (o q) B)) (fun j u => by_contra fun t => e ⟨j, u, t⟩) q₀)
  have e : ∀ F : DifferentialGeneratingSystem D μ₀ → ℂ, (∑ q, LinearMap.funLeft ℂ ℂ (aeval_preserves_congruence (o q))) F = fun B => ∑ q, F (aeval_preserves_congruence (o q) B) := fun F =>
    (LinearMap.sum_apply _ _ _).trans (funext fun B => Finset.sum_apply _ _ _)
  have a := (weighted_irreducibility_prod (Finset.range (j + 1)) fun _ => h1).map (Γ' := Γ) (∑ q, LinearMap.funLeft ℂ ℂ (aeval_preserves_congruence (o q))) fun k χ F a => by
    have b := transpose_mul_block_diagonal Finset.univ fun q _ => is_form_comp_of_conjugate_mem (l (ist_100 q)) (nm _ (l (ist_100 q))) a
    rw [e]
    refine ⟨b.holo, b.wt, fun β u x B' t => ?_, b.index, b.bdd⟩
    obtain ⟨π, p⟩ := (matrix_criterion_of_valuation_reduction _ (inv_mem u)).2
    exact (π.sum_comp fun q => F (aeval_preserves_congruence (o q) (aeval_preserves_congruence β⁻¹ B'))).symm.trans (Finset.sum_congr rfl fun q _ => (congrArg F (by
      rw [← paired_matrix_action_mul, ← paired_matrix_action_mul, inv_mul_cancel_right])).trans (form_invariant_under_group_action a (p q) (exists_fraction_of_adjoin_eq (l (ist_100 q)) t)))
  rw [e, Finset.prod_const, Finset.card_range] at a
  have i0 := derivation_coordinate_eq_sum.trans_le def_101
  refine ⟨_, a.mono (Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left _ (pow_pos (Nat.zero_lt_of_lt i0) 2)))
    ((Nat.mul_le_mul i0 (Nat.mul_le_mul_right δ def_101)).trans_eq (by ring)), deriv_eq_sub_base_value, ?_⟩
  rintro _ ⟨γ, u, x, t, rfl⟩ B' w
  exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ (mul_mem (ist_100 q) u) x t _ (action_mul _ γ x ▸ exists_fraction_of_adjoin_eq (l (ist_100 q)) w))).trans
    (zero_pow j.succ_ne_zero)
omit c nm in
@[reducible] def map_tensor_action_1 (n : ℕ) : MulAction (matrix_transformation_group n) (complex_coordinate_condition n ℂ) where
  smul := ac
  one_smul := matrix_combination_single
  mul_smul := action_mul
attribute [local instance] map_tensor_action_1
theorem definable_chart_fiber_condition (aut : zilber_pink_height_bound_13) (sp : analytic_matrix_condition_6) (bounded_polynomial_projection : arithmetic_subgroup_polynomial_family) (p : μ₀ ∈ homogeneous_system_of_integral_extension D) (h : ArithmeticAlgebra.sta_100 D μ₀ N i) (h' : ArithmeticAlgebra.sta_100 D μ₀ Γ R) (l : N ≤ Γ) :
    ∃ T : Finset (matrix_transformation_group n), T.card ≤ i ∧ NoetherianSetSystem Γ T (i ^ 2) (SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ N)) (SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ))
      (dyadic_derivation_condition D μ₀ N) (dyadic_derivation_condition D μ₀ Γ) (K D μ₀ N) (K D μ₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have d := bounded_polynomial_projection _ D μ₀ p N (exists_uniform_integral_span_bound h)
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, matrix_reduction_of_auxiliary_bounds d, matrix_reduction_of_auxiliary_bounds (bounded_polynomial_projection _ D μ₀ p Γ (exists_uniform_integral_span_bound h')),
    (matrix_reduction_of_auxiliary_bounds d).dot_product_ad_eq ((exists_separating_basis_polynomial c (δ := 0)).2 ⟨empty_subset _, fun _ _ _ _ => ⟨1, weighted_irreducibility_sub_one, one_ne_zero, nofun⟩⟩), fun Y Z y z =>
      saturation_of_divisor_data.2 ⟨union_subset (saturation_of_divisor_data.1 y).1 (saturation_of_divisor_data.1 z).1, fun x u n =>
        let ⟨_, evr_100, blm_100, def_100⟩ := (saturation_of_divisor_data.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := (saturation_of_divisor_data.1 z).2 x u fun v => n (.inr v)
        ⟨_, filtered_piece_mul_mem evr_100 c1, mul_ne_zero blm_100 c2, fun σ v => mul_eq_zero.2 (v.imp (def_100 σ) (curve_point_vanishing_of_fiber_hypotheses σ))⟩⟩, d, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun F m => (z m).imp fun f y => ⟨y.1.map .id fun _ _ _ a =>
      ⟨a.holo, a.wt, fun γ g => a.inv γ (l g), a.index, a.bdd⟩, y.2⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => saturation_of_divisor_data.2 ⟨(sInter_subset_of_mem v).trans (saturation_of_divisor_data.1 (k V v)).1, fun x u z => ?_⟩,
    fun k => ⟨fun γ g => invariant_condition_image c nm (h'.1 γ g) k, level_change_degree_bound c nm h h'.1 k⟩, exi_104 c (exists_uniform_integral_span_bound h'), fun Y => ?_, fun z => ⟨(sp _ D μ₀ p N _ (exists_uniform_integral_span_bound h) z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => PolynomialMethods.B.FiniteRelationWitnesses.smul_eq_cast_mul_vec (exi_104 c (exists_uniform_integral_span_bound h) y) u⟩
  · obtain ⟨W, w, y⟩ : ∃ W ∈ 𝒱, x ∉ W := by simpa using z
    exact ((saturation_of_divisor_data.1 (k W w)).2 x u y).imp fun F a => ⟨a.1, a.2.1, fun σ s => a.2.2 σ (s W w)⟩
  · simp only [exists_lattice_span_presentation aut p]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (top_saturation_saturation l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t,
      e'.trans ((congrArg _ e).trans (top_saturation_saturation l))⟩⟩
  · intro γ g
    replace g : γ ∈ H c := h'.1 γ g
    obtain ⟨U, u, t, rfl⟩ := (exists_lattice_span_presentation aut p).1 z
    obtain ⟨U', u', e⟩ := specialization_bounds_eq g u
    refine (exists_lattice_span_presentation aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨β, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ g β v, _, ⟨x, m, rfl⟩, show ac γ _ = _ by rw [action_mul, ac_inv_ac_cancel, action_mul]⟩
    · rintro _ ⟨β, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (inv_mem g) β v, x, m, rfl⟩, show ac γ _ = _ by simp only [← action_mul]; simp [mul_assoc]⟩
end ArithmeticMatrix.PolynomialCoefficientBounds
namespace ArithmeticAlgebra
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PolynomialCoefficientBounds PolynomialMatrix_4

theorem modular_matrix_of_polynomial_projection (aut : zilber_pink_height_bound_13) (sp : analytic_matrix_condition_6) (bounded_polynomial_projection : arithmetic_subgroup_polynomial_family) : paired_indices_of_signed_level_realization := fun n D μ₀ p Λ Γ R C exi_138 _ a b local_congruence_of_intertwining h => by
  have c : ZeroFreePolydisc.BoundedCoefficientFamily D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => PolynomialSubstitution_15.exists_profile_system aut p, fun _ _ _ => PolynomialSubstitution_15.exists_invertible_basis_change aut p⟩
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', h_loc_9356, h_loc_18714⟩ := a.2
  obtain ⟨N, U, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := PolynomialMethods.B.FiniteRelationWitnesses.exists_quartic_duplication_matrix (H := H c) t2 h_loc_18714
  have i : sta_100 D μ₀ N (R * R).factorial := ⟨fun γ g => b.1 γ (n1 g), U, eight_mul_sq_le_add_three_cube.trans (Nat.factorial_le (Nat.mul_le_mul t1 h_loc_9356)), mixed_sum_le_cube⟩
  obtain ⟨P, -, u⟩ := definable_chart_fiber_condition c polynomial_bound_by_sixth_power aut sp bounded_polynomial_projection p i b n1
  obtain ⟨Q, bracket_quadratic_form_le, q⟩ := definable_chart_fiber_condition c polynomial_bound_by_sixth_power aut sp bounded_polynomial_projection p i a power_growth_estimate_of_le_pow
  let := map_tensor_action_1 n
  refine finite_bound_reparametrize (fun x => (x + 1).factorial) id (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (complex_function_space_subset_higher_forms l), e⟩) (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans finite_forms_subset_complex_function_space, e⟩)
    (fun x => x.le_succ.trans (Nat.self_le_factorial _)) (u.up (pow_pos (Nat.factorial_pos _) 2) (q.exists_prime_le_of_derivative_det_not_mem (finite_bound_reparametrize (K := CutOutInWeight_1 D μ₀ Λ) id
      (fun x => (x + 1).factorial) (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (finite_forms_subset_complex_function_space.trans (complex_function_space_mono l)), e⟩)
      (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans (complex_function_space_subset_higher_forms le_rfl), e⟩) (fun _ => le_rfl) h fun _ => le_rfl))) fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.measure_singleton_eq_zero (Nat.le_add_left _ _)).mul (Le.measure_singleton_eq_zero (Nat.le_add_left _ _))).norm_group_error_le
  have s : ∀ {x a}, Le 99 (x + R) a → a ≤ PolynomialMethods.A 1 (x + R) := fun l =>
    have : 65536 ≤ R := exi_138
    (valuation_comparison_of_relations (ContainsSpecialLinear_1.mono exi_138 (Nat.le_add_left _ _)) l).trans (exponential_bound_le_ackermann (by omega) (by omega))
  exact s (((f.pow Le.exists_exponential_counting_parameters).mul ((Le.pow Le.exists_exponential_counting_parameters (Le.hei_100 bracket_quadratic_form_le f)).mul ((Le.hei_100 bracket_quadratic_form_le f).mul (Le.measure_singleton_eq_zero ((local_congruence_of_intertwining
    (s (((f.pow Le.exists_exponential_counting_parameters).mul (Le.measure_singleton_eq_zero (Nat.le_add_right _ _))).add Le.exists_exponential_counting_parameters).norm_group_error_le)).trans (Nat.le_add_right _ _)))))).add Le.exists_exponential_counting_parameters).norm_group_error_le
theorem exists_common_coordinate_indexing (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (emb : tagged_matrix_analytic_condition) (grp : even_theta_relations_condition_5) (homogeneous_pullback_vanishing : archimedean_polynomial_condition) (aut : zilber_pink_height_bound_13) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (sp : analytic_matrix_condition_6) : paired_indices_of_signed_level_realization :=
  modular_matrix_of_polynomial_projection aut sp (polynomial_condition_of_exp_action a.b.admissible_submodule_condition_1 x.base emb grp homogeneous_pullback_vanishing aut zero_free_polydisc_iff_ring_bifiltration)
end ArithmeticAlgebra
