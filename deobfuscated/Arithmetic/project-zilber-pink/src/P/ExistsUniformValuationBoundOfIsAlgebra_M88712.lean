import P.FlatConditionTranspose_M75895
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

open IsLocalRing
variable (H Λ R) in
def finite_matrix_condition_1 : Prop := ∀ ν, ∀ g ∈ G H Λ (⊤ : Subring R), IsUnit (lead H ν g) →
  ∃ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (homogeneous_pullback_vanishing Λ ν) (⊤ : Subring R), g = u * m * u'
theorem affine_relations_top_of_factorial_unit {c : ℕ} (h : IsUnit (c.factorial : R)) : AffineRelationSystem c (⊤ : Subring R) := let ⟨b, hb⟩ := h.exists_left_inv; ⟨b, trivial, hb⟩
theorem is_unit_factorial_of_le_1 {c c' : ℕ} (h : c ≤ c') (u : IsUnit (c'.factorial : R)) : IsUnit (c.factorial : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem exists_factorial_weight_bound (exi_138 : eventual_linear_change_height_criterion) (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → SeparatedWeightBounds H R ∧ ∀ Λ, finite_matrix_condition_1 H R Λ := by
  obtain ⟨c1, h1⟩ := auxiliary_family_mono σ
  obtain ⟨c2, -, h2⟩ := exi_138 n l H σ
  refine ⟨c1 + c2, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (affine_relations_top_of_factorial_unit (is_unit_factorial_of_le_1 (by omega) u)) ν g ⟨?_, parabolic_lie_automorphism_of_mem γ.toPairedRepresentationBounds hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
theorem is_unit_lead_of_mul_eq_one [IsLocalRing R] (e : g * g' = 1) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ¬IsUnit (g a b)) : IsUnit (lead H ν g) := by
  have d := twoBlockTriangular_det ((residue R).mapMatrix g) (fun a => 0 ≤ H.wt a ⬝ᵥ ν) fun a p b q =>
    (residue_eq_zero_iff _).2 (h a b (by
      have p' : ¬0 ≤ H.wt a ⬝ᵥ ν := p
      have q' : 0 ≤ H.wt b ⬝ᵥ ν := q
      rw [sub_dotProduct]; omega))
  have u : IsUnit ((residue R).mapMatrix g).det := by rw [← RingHom.map_det]; exact (isUnit_det_of_right_inverse e).map _
  rw [d] at u
  refine (residue_ne_zero_iff_isUnit _).1 ?_
  rw [lead, RingHom.map_det]
  exact (isUnit_of_mul_isUnit_left u).ne_zero
theorem entry_eq_zero_of_weight_nonpos (γ : PairedRepresentationBounds H R) (h : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) {a b} (e : a ≠ b) (f : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0) : g a b = 0 := by
  have := ((mem_padic_subfield_top_iff γ).1 h).2 a b fun z => f.not_gt z.2
  rwa [Matrix.sub_apply, one_apply_ne e, sub_zero] at this
theorem mem_valued_group_top (h : g ∈ bounded_lattice_pairs_of_mem H Λ A ν) : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν :=
  unipotent_induction (P := (· ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν)) (one_mem _) (fun _ _ b _ _ => coordinate_mem_padic_subfield b.1 b.2 trivial) (fun _ _ => mul_mem) h
theorem mem_orthogonal_top_iff {v} : v ∈ homogeneous_pullback_vanishing Λ ν ↔ v ∈ Λ ∧ v ⬝ᵥ ν = 0 := Iff.rfl
theorem mem_torus_of_bounded_product (r : BoundedProductRing H Λ ν) (h : g ∈ G H (homogeneous_pullback_vanishing Λ ν) A) : g ∈ T H A :=
  group_generator_induction (Λ := homogeneous_pullback_vanishing Λ ν) (P := (· ∈ T H A)) (fun u a => mem_coordinate_space_iff.2 ⟨u, a, rfl⟩)
    (fun i a b _ _ => (r i a (mem_orthogonal_top_iff.1 b).1 (mem_orthogonal_top_iff.1 b).2).elim) (fun _ _ => mul_mem) h
theorem SeparatedWeightBounds.exists_torus_factorization [IsLocalRing R] (γ : SeparatedWeightBounds H R) (exi_138 : finite_matrix_condition_1 H R Λ) (hμ : BoundedProductRing H Λ μ) (hν : BoundedProductRing H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ s ∈ iterated_twisted_derivation H Λ ⊤, ∃ v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ν), ∃ t ∈ T H ⊤, ∃ v' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, g = u * s * (v * t * v') := by
  obtain ⟨u, a, s, b, y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, rfl⟩ := γ.left_mul_mem_of_stable_generators hμ hν (J := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν})
    ⟨one_mem _, by rw [map_one]; exact one_mem _⟩ (fun i a p q r y hy => ⟨mul_mem (root_element_mem_1 p q trivial) hy.1, by
      rw [map_mul, map_matrix_generator _ γ.two]
      refine r.elim (fun r => mul_mem (coordinate_mem_padic_subfield q r trivial) hy.2) fun r => ?_
      rw [(residue_eq_zero_iff _).2 r, root_element_zero, one_mul]; exact hy.2⟩) hg
  obtain ⟨y', -, e⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds mixed_anticommutator_eq_scaled_delta
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := exi_138 ν y mixed_anticommutator_eq_scaled_delta (is_unit_lead_of_mul_eq_one e fun a b f => (residue_eq_zero_iff _).1
    (entry_eq_zero_of_weight_nonpos (γ.map (residue R)).toPairedRepresentationBounds y2 (fun z => by simp [z] at f) f.le))
  exact ⟨u, a, s, b, v, v1, t, mem_torus_of_bounded_product hν t1, v', v2, rfl⟩
section
variable (h2 : IsUnit (2 : A)) {M : transform_compatible n A}
include h2
theorem subtype_map_matrix_mem (h : M ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) : A.subtype.mapMatrix M ∈ bounded_lattice_pairs_of_mem H Λ A ν := (map_unipotent_subtype A h2 _).le ⟨M, h, rfl⟩
theorem map_mem_generated_group (h : M ∈ G H Λ ⊤) : A.subtype.mapMatrix M ∈ G H Λ A := (exists_unit_lifting_transform A h2 _).le ⟨M, h, rfl⟩
theorem subtype_matrix_mem_twisted_derivation (h : M ∈ iterated_twisted_derivation H Λ ⊤) : A.subtype.mapMatrix M ∈ iterated_twisted_derivation H Λ A :=
  let ⟨a, w, b, c⟩ := h; ⟨map_mem_generated_group h2 a, w, fun s t f => congrArg Subtype.val (b s t f), c⟩
theorem exists_subring_matrix_lift (h : g ∈ G H Λ A) : ∃ M ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix M :=
  let ⟨M, a, b⟩ := (exists_unit_lifting_transform A h2 Λ).ge h; ⟨M, a, b.symm⟩
end
section
variable [IsLocalRing A] (γ : SeparatedWeightBounds H A) (exi_138 : finite_matrix_condition_1 H A Λ)
include γ exi_138
theorem SeparatedWeightBounds.exists_unipotent_torus_factorization (hμ : BoundedProductRing H Λ μ) (hν : BoundedProductRing H Λ ν) (hg : g ∈ G H Λ A) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ A μ, ∃ s ∈ iterated_twisted_derivation H Λ A, ∃ v ∈ bounded_lattice_pairs_of_mem H Λ A (-ν), ∃ t ∈ T H A, ∃ v' ∈ bounded_lattice_pairs_of_mem H Λ A ν, g = u * s * (v * t * v') := by
  obtain ⟨M, a, rfl⟩ := exists_subring_matrix_lift γ.two hg
  obtain ⟨u, a1, s, a2, v, a3, t, le_one_sub_inv_mul, v', iterate_two_pow_le_ack, rfl⟩ := γ.exists_torus_factorization exi_138 hμ hν a
  exact ⟨_, subtype_map_matrix_mem γ.two a1, _, subtype_matrix_mem_twisted_derivation γ.two a2, _, subtype_map_matrix_mem γ.two a3, A.subtype.mapMatrix t, (map_top_torus_subtype A).le ⟨t, le_one_sub_inv_mul, rfl⟩, _,
    subtype_map_matrix_mem γ.two iterate_two_pow_le_ack, by simp only [map_mul]⟩
theorem SeparatedWeightBounds.exists_bounded_integral_realization (hg : g ∈ G H Λ A) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ∀ r ∈ A, g a b * r ≠ 1) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ A (-ν), ∃ m ∈ G H (homogeneous_pullback_vanishing Λ ν) A, ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ A ν, g = u * m * u' := by
  obtain ⟨M, a, rfl⟩ := exists_subring_matrix_lift γ.two hg
  obtain ⟨M', -, e⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds a
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := exi_138 ν M a (is_unit_lead_of_mul_eq_one e fun a b f z => let ⟨r, r1, r2⟩ := exists_mul_eq_one_of_is_unit z; h a b f r r1 r2)
  exact ⟨_, subtype_map_matrix_mem γ.two v1, _, map_mem_generated_group γ.two t1, _, subtype_map_matrix_mem γ.two v2, by simp only [map_mul]⟩
end

variable {ϖ : Rˣ} {r : ℤ}
theorem nonnegative_zpow_mem (h : ϖ.1 ∈ A) (hr : 0 ≤ r) : (ϖ ^ r).1 ∈ A := by
  lift r to ℕ using hr; rw [_root_.zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem h _
theorem uniformizer_zpow_mem_iff (h : ϖ.1 ∈ A) (h' : ϖ⁻¹.1 ∉ A) : (ϖ ^ r).1 ∈ A ↔ 0 ≤ r := ⟨fun a => by_contra fun f => h' (by
  have := mul_mem a (nonnegative_zpow_mem h (r := -r - 1) (by omega))
  rwa [← Units.val_mul, ← _root_.zpow_add, show r + (-r - 1) = -1 by ring, _root_.zpow_neg_one] at this), nonnegative_zpow_mem h⟩
theorem rpow_two_div_eq (ν) (ϖ : Rˣ) : H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ = 1 := by rw [matrix_pow_prod_add_single, add_neg_cancel]; simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic]
theorem unit_parameter_mem_top (ν) (ϖ : Rˣ) : H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ ∈ T H (⊤ : Subring R) := cocharacter_eq_diagonal_powers (H := H) ν ϖ ▸ unit_parameter_mem_torus _
theorem Mat_100.exists_uniform_valuation_bound_of_is_algebraic {w : complex_vector_locus l} (h : Mat_100 H w g) (e : ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν) (ϖ : Rˣ) : g * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ = H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ * g := Matrix.ext fun a b => by
  rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a = w (H.wt b)
  · rw [f, e, mul_comm]
  · rw [h a b f, zero_mul, mul_zero]
theorem commute_with_weight_operator (h : g ∈ G H Λ A) (k : ∀ v ∈ Λ, v ⬝ᵥ ν = 0) (ϖ : Rˣ) : g * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ = H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * g := Matrix.ext fun a b => by
  rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a - H.wt b ∈ Λ
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (k _ f)), mul_comm]
  · rw [mem_homogeneous_monomial_circuit_1 h a b f, zero_mul, mul_zero]
theorem exists_dual_coordinate_expansion (w : complex_vector_locus l) (ν : Fin l → ℤ) : ∃ μ, ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν := by
  refine ⟨fun k => w.symm (Pi.single k 1) ⬝ᵥ ν, fun v => ?_⟩
  conv_rhs => rw [← w.symm_apply_apply v, pi_eq_sum_univ' (w v), map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
variable (H Λ A) in
def admissible_parameter_pair (a b : transform_compatible n R) : Prop := ∃ k ∈ G H Λ A, a = b * k
variable {a b c : transform_compatible n R}
theorem admissible_parameter_pair.rfl : admissible_parameter_pair H Λ A a a := ⟨1, one_mem _, (mul_one _).symm⟩
theorem admissible_parameter_pair.ideal_morphism_transport (h : a = b) : admissible_parameter_pair H Λ A a b := h ▸ .rfl
theorem admissible_parameter_pair.trans (h : admissible_parameter_pair H Λ A a b) (h' : admissible_parameter_pair H Λ A b c) : admissible_parameter_pair H Λ A a c :=
  let ⟨_, p, q⟩ := h; let ⟨_, p', q'⟩ := h'; ⟨_, mul_mem p' p, by rw [q, q', mul_assoc]⟩
theorem admissible_parameter_pair.symm (h : admissible_parameter_pair H Λ A a b) (γ : PairedRepresentationBounds H R) : admissible_parameter_pair H Λ A b a :=
  let ⟨_, p, q⟩ := h; let ⟨k, p', q'⟩ := exists_right_inverse_mem γ p; ⟨k, p', by rw [q, mul_assoc, q', mul_one]⟩
theorem admissible_parameter_pair.mul (h : admissible_parameter_pair H Λ A a b) (c : transform_compatible n R) : admissible_parameter_pair H Λ A (c * a) (c * b) := let ⟨k, p, q⟩ := h; ⟨k, p, by rw [q, mul_assoc]⟩
theorem admissible_pair_of_weight_nonpos (h : ϖ.1 ∈ A) (hg : g ∈ U H A Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) :
    admissible_parameter_pair H Λ A (g * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) := by
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := intertwine_of_root_generators (g := H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ) (G H Λ A) (fun i p q s t => ⟨_, root_element_mem_1 p (k i p q).1 (mul_mem (nonnegative_zpow_mem h (by
    have := (k i p q).2; rw [dotProduct_neg]; omega)) t), torus_root_commutation _ _ i s⟩) hg
  exact ⟨y, mixed_anticommutator_eq_scaled_delta, by rw [← one_mul g, ← rpow_two_div_eq (H := H) ν ϖ, mul_assoc _ _ g, y2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (rpow_two_div_eq ν ϖ), mul_one]⟩
theorem parameter_pair_mul_translate (hg : g ∈ T H A) : admissible_parameter_pair H Λ A (g * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) := ⟨g, mem_group_of_mem_torus hg, (rational_adjoint_span_of_mem hg).exists_uniform_valuation_bound_of_is_algebraic (fun _ => _root_.rfl) ϖ⟩
theorem SeparatedWeightBounds.rational_adjoint_span_of_root_product (γ : SeparatedWeightBounds H A) (c : InvariantPolynomialCorrespondence H i j m ν) (hm : IsUnit (m : A)) : ∃ b ∈ A, Mat_100 H (cusp_norm_bounds _ ν c.two) (x H i 1 * x H j b * x H i 1) := by
  obtain ⟨p, hp, up⟩ := mat_110 γ.toPairedRepresentationBounds hm
  obtain ⟨r, r1, r2⟩ := exists_mul_eq_one_of_is_unit up
  have add_le_mul_add_div : A.subtype p * r = 1 := r2
  exact ⟨-r, neg_mem r1, rational_adjoint_span_triple (γ.map A.subtype).toPairedRepresentationBounds c (p := A.subtype p)
    (by simpa only [map_mul, map_ofNat, map_intCast] using congrArg A.subtype hp) (by linear_combination -add_le_mul_add_div)⟩

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
