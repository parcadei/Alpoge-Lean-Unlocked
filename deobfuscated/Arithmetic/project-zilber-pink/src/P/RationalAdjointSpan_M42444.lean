import P.AdjointRelationOfTraceSqEq_M77761
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

variable (H Λ) in
def BoundedProductRing (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ν ≠ 0
theorem BoundedProductRing.exi_106 (h : BoundedProductRing H Λ ν) : BoundedProductRing H Λ (-ν) := fun i a b => by rw [dotProduct_neg]; exact neg_ne_zero.2 (h i a b)
theorem dot_one_pos_of_nonneg {v : Fin l → ℤ} (h : 0 ≤ v) (h0 : v ≠ 0) : 0 < v ⬝ᵥ 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  exact Finset.sum_pos' (fun k _ => by simpa using h k) ⟨k, Finset.mem_univ _, by simpa using lt_of_le_of_ne (h k) (Ne.symm hk)⟩
theorem bounded_product_of_standard (σ : Std H) : BoundedProductRing H Λ 1 := fun i a _ => (σ.base.2 i).elim (fun h => (dot_one_pos_of_nonneg h a).ne') fun h e => by
  have := dot_one_pos_of_nonneg (neg_nonneg.2 h) (neg_ne_zero.2 a)
  rw [neg_dotProduct, e] at this; omega
variable (H Λ) in
structure SplitLieQuotient (i : Fin n) (ν finset_spec ν' : Fin l → ℤ) : Prop where
  mem : H.wt i ∈ Λ
  pos : 0 < H.wt i ⬝ᵥ ν
  zero : H.wt i ⬝ᵥ finset_spec = 0
  neg : H.wt i ⬝ᵥ ν' < 0
  positive_pairings : ∀ a, a ≠ i → H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ finset_spec ∧ 0 < H.wt a ⬝ᵥ ν'
theorem con_101 (σ : Std H) (hν : BoundedProductRing H Λ ν) (h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0) :
    ∃ i finset_spec ν', H.wt i ⬝ᵥ μ < 0 ∧ SplitLieQuotient H Λ i ν finset_spec ν' := by
  obtain ⟨i, hi, exi_136⟩ := Set.exists_min_image {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0} (fun i => H.wt i ⬝ᵥ ν) (Set.toFinite _) h
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨j, e⟩ := adj_100 σ i
  obtain ⟨_, ρ, c⟩ := σ.homogeneous_triple_comparison (weight_ne_zero_of_dot_ne_zero h2.ne') e
  refine ⟨i, (2 : ℤ) • ν - (H.wt i ⬝ᵥ ν) • ρ, (4 : ℤ) • ν - (2 * (H.wt i ⬝ᵥ ν) + 1) • ρ, h3, h1, h2, ?_, ?_, fun a a1 a2 a3 => ?_⟩ <;>
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  · rw [c.two]; omega
  · rw [c.two]; omega
  have blm_100 := (c.norm_sq_mul_pow_le_sum_of_squares a).2
  by_cases k : 0 < H.wt a ⬝ᵥ ρ
  · obtain ⟨b, hb⟩ := exists_prime_le_of_derivative_det_not_mem c k
    have e1 := H.transfer_invariant_valuation_predicate _ _ _ hb
    have exi_122 : H.wt b ≠ 0 := fun z => a1 (H.one _ _ (by rw [e1, z, add_zero]) (weight_ne_zero_of_dot_ne_zero a3.ne'))
    have evr_100 : H.wt b ∈ Λ := by simpa [e1] using sub_mem a2 h1
    obtain ⟨b', e'⟩ := adj_100 σ b
    have e2 : ∀ s, H.wt a ⬝ᵥ s = H.wt i ⬝ᵥ s + H.wt b ⬝ᵥ s := fun s => by rw [e1, add_dotProduct]
    have bracket_quadratic_form_le := hν b exi_122 evr_100
    have definable_formula_exists_arrays := e2 ν
    have eva_104 := e2 μ
    have definable_exists_finite_coefficient_data := weight_dot_eq_neg_of_add_eq_zero e' ν
    have normal_level_polynomial_bound := weight_dot_eq_neg_of_add_eq_zero e' μ
    have definable_determinant_product_equations : 0 < H.wt b ⬝ᵥ ν := by
      by_contra f
      by_cases f' : H.wt a ⬝ᵥ μ < 0
      · have : H.wt i ⬝ᵥ ν ≤ H.wt a ⬝ᵥ ν := exi_136 a ⟨a2, a3, f'⟩
        omega
      · have : H.wt i ⬝ᵥ ν ≤ H.wt b' ⬝ᵥ ν := exi_136 b' ⟨adjoint_mem_marked_fiber e' evr_100, by omega, by omega⟩
        omega
    have := mul_nonneg h2.le (sub_nonneg.2 blm_100)
    constructor <;> nlinarith
  · have := mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 k))
    constructor <;> nlinarith
theorem SplitLieQuotient.weight_pairing_pos {finset_spec ν'} (d : SplitLieQuotient H Λ i ν finset_spec ν') (σ : Std H) (hν : BoundedProductRing H Λ ν) {a} (h : H.wt a ∈ Λ) (p : 0 < H.wt a ⬝ᵥ finset_spec) :
    a ≠ i ∧ 0 < H.wt a ⬝ᵥ ν := by
  obtain ⟨b, e⟩ := adj_100 σ a
  have q0 := hν a (weight_ne_zero_of_dot_ne_zero p.ne') h
  have bracket_quadratic_form_le := weight_dot_eq_neg_of_add_eq_zero e finset_spec
  have definable_formula_exists_arrays := d.positive_pairings b (fun f => by rw [f, d.zero] at bracket_quadratic_form_le; omega) (adjoint_mem_marked_fiber e h)
  rw [weight_dot_eq_neg_of_add_eq_zero e, bracket_quadratic_form_le] at definable_formula_exists_arrays
  exact ⟨fun f => by rw [f, d.zero] at p; omega, by omega⟩
theorem weight_induction_2 (σ : Std H) (hμ : BoundedProductRing H Λ μ) {P : (Fin l → ℤ) → Prop}
    (st : ∀ i ν finset_spec ν', BoundedProductRing H Λ ν → BoundedProductRing H Λ ν' → H.wt i ⬝ᵥ μ < 0 → SplitLieQuotient H Λ i ν finset_spec ν' → P ν' → P ν)
    (b : ∀ ν, (∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 < H.wt i ⬝ᵥ μ) → P ν) (hν : BoundedProductRing H Λ ν) : P ν := by
  obtain ⟨N, hN⟩ : ∃ N, {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0}.ncard < N := ⟨_, Nat.lt_succ_self _⟩
  induction N generalizing ν with
  | zero => omega
  | succ N ih =>
    by_cases h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0
    · obtain ⟨i, finset_spec, ν', h3, d⟩ := con_101 σ hν h
      have shifted_commutator_sandwich_eq_zero : ∀ a, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (H.wt a ⬝ᵥ ν' < 0 → H.wt a ⬝ᵥ μ < 0) := fun a b c => by
        by_cases f : a = i
        · rw [f]; exact ⟨d.neg.ne, fun _ => h3⟩
        · have := d.positive_pairings a f b c; omega
      have mul_106 : ∀ a, H.wt a ≠ 0 → H.wt a ∈ Λ → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (0 < H.wt a ⬝ᵥ ν' → H.wt a ⬝ᵥ μ < 0 → 0 < H.wt a ⬝ᵥ ν) := fun a b c => by
        obtain ⟨a', e'⟩ := adj_100 σ a
        have q0 := hν a b c
        have bracket_quadratic_form_le := shifted_commutator_sandwich_eq_zero a c
        have definable_formula_exists_arrays := shifted_commutator_sandwich_eq_zero a' (adjoint_mem_marked_fiber e' c)
        rw [weight_dot_eq_neg_of_add_eq_zero e', weight_dot_eq_neg_of_add_eq_zero e', weight_dot_eq_neg_of_add_eq_zero e'] at definable_formula_exists_arrays
        omega
      have r : BoundedProductRing H Λ ν' := fun a b c => (mul_106 a b c).1
      refine st i ν finset_spec ν' hν r h3 d (ih r (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite _)) (Nat.le_of_lt_succ hN)))
      exact ⟨fun a c => ⟨c.1, (mul_106 a (weight_ne_zero_of_dot_ne_zero c.2.1.ne') c.1).2 c.2.1 c.2.2, c.2.2⟩, fun c => d.neg.not_gt (c ⟨d.mem, d.pos, h3⟩).2.1⟩
    · exact b ν fun i a c => lt_of_le_of_ne (not_lt.1 fun e => h ⟨i, a, c, e⟩) (hμ i (weight_ne_zero_of_dot_ne_zero c.ne') a).symm
theorem presentation_add_mem (Λ : IntegralLieBracketBasis l) : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem mem_padic_subfield_top_iff (γ : PairedRepresentationBounds H R) : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν ↔ SurjectiveParabolicLieEndomorphism H.L g ∧ g - 1 ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ν 0) :=
  ⟨fun h => (γ.universal_polynomial_eq_sum (presentation_add_mem Λ)).ge h, fun h => (γ.universal_polynomial_eq_sum (presentation_add_mem Λ)).le h⟩
theorem list_product_mem {S : Submonoid (transform_compatible n R)} {s : List (Fin n)} {a : complex_coordinate_condition n R} (h : ∀ i ∈ s, x H i (a i) ∈ S) : F H s a ∈ S :=
  list_prod_mem fun _ b => by obtain ⟨i, c, rfl⟩ := List.mem_map.1 b; exact h i c
theorem split (γ : PairedRepresentationBounds H R) (h1 : H.wt i ∈ Λ) (h2 : 0 < H.wt i ⬝ᵥ ν) (hg : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) :
    ∃ u ∈ U H ⊤ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν ∧ v ≠ H.wt i}, ∃ a, g = u * x H i a := by
  classical
  obtain ⟨s, nd, hs⟩ : ∃ s : List (Fin n), s.Nodup ∧ ∀ a, a ∈ s ↔ a ≠ i ∧ H.wt a ∈ arithmetic_function_family_of_intertwining Λ ν 0 :=
    ⟨((Finset.univ.filter fun a => H.wt a ∈ arithmetic_function_family_of_intertwining Λ ν 0).erase i).toList, Finset.nodup_toList _, by simp⟩
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.addition_formula_derivatives (presentation_add_mem Λ) (s := s.concat i) (List.Nodup.concat (fun b => ((hs i).1 b).1 rfl) nd) (fun a => by
    rw [List.concat_eq_append, List.mem_append, List.mem_singleton, hs]
    by_cases f : a = i
    · exact iff_of_true (Or.inr f) (f ▸ ⟨h1, h2⟩)
    · simp [f]) ((mem_padic_subfield_top_iff γ).1 hg)
  refine ⟨F H s a, list_product_mem fun b c => ?_, a i, by simp [F]⟩
  obtain ⟨c1, c2⟩ := (hs b).1 c
  exact root_element_mem (ne_zero_of_mem_transport c2) ⟨c2.1, c2.2, fun f => c1 (H.one _ _ f (ne_zero_of_mem_transport c2))⟩ trivial
section
variable (γ : PairedRepresentationBounds H R) (σ : Std H) {Z : Set (transform_compatible n R)}
  (int_109 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (hμ : BoundedProductRing H Λ μ)
include γ σ int_109 hμ
theorem exists_mul_representative (hν : BoundedProductRing H Λ ν) (hg : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) {z} (hz : z ∈ Z) : ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z' := by
  refine weight_induction_2 σ hμ (P := fun ν => ∀ g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, ∀ z ∈ Z, ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z')
    (fun i ν finset_spec ν' _ _ _ d ih g hg z hz => ?_) (fun ν h g hg z hz => ⟨g, mem_of_positive_weights hg fun i _ b => ⟨b.1, h i b.1 b.2⟩, z, hz, rfl⟩) hν g hg z hz
  obtain ⟨j, e⟩ := adj_100 σ i
  obtain ⟨v, wed_100, a, rfl⟩ := split γ d.mem d.pos hg
  obtain ⟨b, z', hz', e1⟩ := int_109 i j (weight_ne_zero_of_dot_ne_zero d.pos.ne') d.mem e a z hz
  rw [mul_assoc, e1, ← mul_assoc]
  exact ih _ (mul_mem (mem_of_positive_weights wed_100 fun a _ c => ⟨c.1, (d.positive_pairings a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).2⟩)
    (coordinate_mem_padic_subfield (adjoint_mem_marked_fiber e d.mem) (by have := d.neg; rw [weight_dot_eq_neg_of_add_eq_zero e]; omega) trivial)) z' hz'
theorem exists_ring_model_of_galois_rat_func (h1 : 1 ∈ Z) (hT : ∀ u, ∀ z ∈ Z, exists_uniform_fixed_space_bounds H u * z ∈ Z) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ z ∈ Z, g = u * z := by
  have := group_generator_induction (P := fun g => ∀ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∀ z ∈ Z, ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ z' ∈ Z, g * (u * z) = u' * z')
    (fun t _ u a z b => ?_) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) hg 1 (one_mem _) 1 h1
  · simpa using this
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := torus_normalizes_unipotent (unit_parameter_mem_torus t) a
    exact ⟨y, mixed_anticommutator_eq_scaled_delta, _, hT t z b, by rw [← mul_assoc, y2, mul_assoc]⟩
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (coordinate_mem_padic_subfield b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, map_zeta_ratio_inv_action, p2, projection_eq_of_bracket_eq_zero⟩ := exists_mul_representative γ σ int_109 hμ.exi_106 hμ d f
    rw [projection_eq_of_bracket_eq_zero, ← mul_assoc]
    exact exists_mul_representative γ σ int_109 hμ hμ.exi_106 (mul_mem (coordinate_mem_padic_subfield b (by have := hμ i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, map_zeta_ratio_inv_action, p2, projection_eq_of_bracket_eq_zero⟩ := pb u d z f
    rw [mul_assoc, projection_eq_of_bracket_eq_zero]
    exact pa u1 p1 map_zeta_ratio_inv_action p2
end

abbrev complex_vector_locus (l : ℕ) := (Fin l → ℤ) ≃+ (Fin l → ℤ)
variable (H) in
def Mat_100 (w : complex_vector_locus l) (g : transform_compatible n R) : Prop := ∀ a b, H.wt a ≠ w (H.wt b) → g a b = 0
variable (H R) in
def IsScaledOrthogonalProjection (v : Fin l → ℤ) : transform_compatible n R := diagonal fun a => if H.wt a = v then 1 else 0
variable {w w' : complex_vector_locus l}
theorem Mat_100.weighted_derivative_sequence (h : Mat_100 H w g) (v) : IsScaledOrthogonalProjection H R (w v) * g = g * IsScaledOrthogonalProjection H R v := Matrix.ext fun a b => by
  rw [IsScaledOrthogonalProjection, IsScaledOrthogonalProjection, diagonal_mul, mul_diagonal]
  by_cases f : H.wt a = w (H.wt b)
  · simp [f]
  · simp [h a b f]
theorem Mat_100.exi_104 (h : Mat_100 H w g) (e : g * g' = 1) : Mat_100 H w.symm g' := fun a b f => by
  have : g' * IsScaledOrthogonalProjection H R (w (H.wt a)) = IsScaledOrthogonalProjection H R (H.wt a) * g' := by
    rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc _ g, h.weighted_derivative_sequence, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have := congrFun (congrFun this a) b
  rw [IsScaledOrthogonalProjection, IsScaledOrthogonalProjection, diagonal_mul, mul_diagonal, if_pos rfl, one_mul, if_neg fun z => f (by rw [z, w.symm_apply_apply]), mul_zero] at this
  exact this.symm
theorem Mat_100.mul (h : Mat_100 H w g) (h' : Mat_100 H w' g') : Mat_100 H (w'.trans w) (g * g') := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases k : H.wt s = w' (H.wt b)
    · rw [h a s (by rwa [k]), zero_mul]
    · rw [h' s b k, mul_zero])
theorem rational_adjoint_span_of_zero_weight (h : g ∈ HomogeneousMonomialCircuit H R {0}) : Mat_100 H (.refl _) g := fun a b f => h a b (sub_ne_zero.2 f)
theorem rational_adjoint_span_of_mem (h : g ∈ T H A) : Mat_100 H (.refl _) g := by
  obtain ⟨u, -, rfl⟩ := mem_coordinate_space_iff.1 h
  exact rational_adjoint_span_of_zero_weight (diagonal_mem_circuit_of_zero_mem (Set.mem_singleton _) _)
theorem Mat_100.valuation_of_directional_difference (h : Mat_100 H w g) (h' : Mat_100 H w.symm g') : g' * g ∈ HomogeneousMonomialCircuit H R {0} := fun a b f =>
  h'.mul h a b fun z => f (by simpa [sub_eq_zero] using z)
theorem exists_uniform_residue_bound (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem exists_ne_zero_in_column [Nontrivial R] (e : g * g' = 1) (j) : ∃ i, g i j ≠ 0 := by
  by_contra! f
  simpa [Matrix.mul_apply, f] using exists_uniform_residue_bound (mul_eq_one_comm.1 e) j j
theorem Mat_100.homogeneous_gradient_estimate (h : Mat_100 H w g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a) (f : a ≠ i) : g a j = 0 :=
  h a j fun z => f (H.one _ _ (z.trans e.symm) (z ▸ (map_ne_zero_iff w w.injective).2 hj))
theorem Mat_100.conj (h : Mat_100 H w g) (hm : SurjectiveParabolicLieEndomorphism H.L g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a : R) :
    g * x H j a = x H i (g i j * a) * g := intertwine_root_element (by rw [hm, binary_lie_comparison_property.homogeneous_gradient_estimate (h.homogeneous_gradient_estimate hj e), ad_smul_of_comm_ring, smul_mul_assoc]) a
theorem Mat_100.ex [Nontrivial R] (h : Mat_100 H w g) (γ : PairedRepresentationBounds H R) (hg : g ∈ G H Λ A) (j) : ∃ i, H.wt i = w (H.wt j) ∧ H.wt i - H.wt j ∈ Λ := by
  obtain ⟨g', -, e⟩ := exists_right_inverse_mem γ hg
  obtain ⟨i, hi⟩ := exists_ne_zero_in_column e j
  exact ⟨i, by_contra fun f => hi (h i j f), by_contra fun f => hi (mem_homogeneous_monomial_circuit_1 hg i j f)⟩
def cusp_norm_bounds (v ν : Fin l → ℤ) (h : v ⬝ᵥ ν = 2) : complex_vector_locus l := AddEquiv.mk' (Function.Involutive.toPerm (fun s => s - (s ⬝ᵥ ν) • v) fun s => by
    simp only [sub_dotProduct, smul_dotProduct, h, smul_eq_mul]; module) fun s t => by
  show s + t - ((s + t) ⬝ᵥ ν) • v = s - (s ⬝ᵥ ν) • v + (t - (t ⬝ᵥ ν) • v)
  rw [add_dotProduct]; module
theorem reflection_apply_1 {v : Fin l → ℤ} (h : v ⬝ᵥ ν = 2) (s) : cusp_norm_bounds v ν h s = s - (s ⬝ᵥ ν) • v := rfl
theorem bracket_eq_zero_of_fixed_by_pow (c : InvariantPolynomialCorrespondence H i j m ν) (two : IsUnit (2 : R)) {p : R} (hp : 2 * p = m) :
    ad H.L R (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1) = diagonal fun a => ((H.wt a ⬝ᵥ ν : ℤ) : R) * p := by
  rw [ad_mul_vec_eq_commutator, coeff_derivative_recurrence, coeff_derivative_recurrence]
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun (congrFun c.exists_integral_commutator_expansion s) t)
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul,
    diagonal_apply] at this
  refine two.mul_left_cancel ?_
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply]
  simp only [map_apply]
  push_cast at this
  rw [this, ← hp]
  split_ifs <;> ring
theorem small (γ : PairedRepresentationBounds H R) {k : ℤ} (h0 : k ≠ 0) (h1 : -4 ≤ k) (h2 : k ≤ 4) : IsUnit (k : R) := by
  have : IsUnit ((12 : ℤ) : R) := by
    convert (γ.two.mul γ.two).mul γ.three using 1; norm_num
  refine isUnit_of_dvd_unit (Int.cast_dvd_cast _ _ ?_) this
  interval_cases k <;> first | exact (h0 rfl).elim | norm_num
theorem rational_adjoint_span_triple (γ : PairedRepresentationBounds H R) (c : InvariantPolynomialCorrespondence H i j m ν) {p a b : R} (hp : 2 * p = m) (e : p * a * b = -1) :
    Mat_100 H (cusp_norm_bounds _ ν c.two) (x H i a * x H j b * x H i a) := by
  have hi : H.wt i ≠ 0 := weight_ne_zero_of_dot_ne_zero (by rw [c.two]; omega)
  have hj := opposite_weight_ne_zero c.adj_100 hi
  have deriv_eq_sub_base_value := weight_dot_eq_neg_of_add_eq_zero c.adj_100 ν
  have m1 := AddSubgroup.mem_zmultiples (H.wt i)
  have hg : x H i a * x H j b * x H i a ∈ G H (.zmultiples (H.wt i)) ⊤ :=
    mul_mem (mul_mem (root_element_mem_1 hi m1 trivial) (root_element_mem_1 hj (adjoint_mem_marked_fiber c.adj_100 m1) trivial)) (root_element_mem_1 hi m1 trivial)
  have D := bracket_eq_zero_of_fixed_by_pow c γ.two hp
  have hh := Ring.mul_inverse_cancel _ γ.two
  have q : ∀ s, ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : R) * p) • (Pi.single s 1 : complex_coordinate_condition n R)) := fun s => by
    rw [ad_mul_vec_eq_neg_swap, D, diagonal_mul_vec_single]
  have bracket_quadratic_form_le := q i
  have definable_formula_exists_arrays := q j
  have eva_104 := ad_mul_vec_eq_neg_swap (L := H.L) (R := R) (Pi.single j 1) (Pi.single i 1)
  rw [deriv_eq_sub_base_value] at definable_formula_exists_arrays
  rw [c.two] at bracket_quadratic_form_le definable_formula_exists_arrays
  obtain ⟨h, common_divisor_coordinates⟩ : ∃ h, ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = h := ⟨_, rfl⟩
  rw [common_divisor_coordinates] at bracket_quadratic_form_le definable_formula_exists_arrays eva_104 D
  have definable_exists_coordinates : ∀ s (a : R) v, x H s a *ᵥ v = v + a • ad H.L R (Pi.single s 1) *ᵥ v + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single s 1) *ᵥ v := fun s a v => by
    rw [x, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, pow_two (ad H.L R (Pi.single s 1)), mulVec_mulVec]
  have tendsto_inv_pow_at_top_zero : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [definable_exists_coordinates, ad_basis_mul_vec_self]; simp
  have r1 : x H i a *ᵥ h = h - (2 * p * a) • (Pi.single i 1 : complex_coordinate_condition n R) := by
    rw [definable_exists_coordinates, bracket_quadratic_form_le, mulVec_neg, mulVec_smul, ad_basis_mul_vec_self]; push_cast; module
  have r2 : x H j b *ᵥ h = h + (2 * p * b) • (Pi.single j 1 : complex_coordinate_condition n R) := by
    rw [definable_exists_coordinates, definable_formula_exists_arrays, mulVec_neg, mulVec_smul, ad_basis_mul_vec_self]; push_cast; module
  have add_le_mul_add_div : x H j b *ᵥ (h - (2 * p * a) • (Pi.single i 1 : complex_coordinate_condition n R)) = -h - (2 * p * a) • (Pi.single i 1 : complex_coordinate_condition n R) := by
    rw [mulVec_sub, mulVec_smul, r2, definable_exists_coordinates, eva_104, mulVec_neg, definable_formula_exists_arrays]
    push_cast
    match_scalars <;> first | ring1 | linear_combination 2 * e | linear_combination (2 * p * b) * e + (2 * p ^ 2 * a * b ^ 2) * hh
  have mul_pow_add_sq_le := parabolic_lie_automorphism_of_mem γ hg h
  rw [← mulVec_mulVec, ← mulVec_mulVec, r1, add_le_mul_add_div, mulVec_sub, mulVec_neg, r1, mulVec_smul, tendsto_inv_pow_at_top_zero, neg_sub, sub_sub_cancel_left, ad_neg_2, D] at mul_pow_add_sq_le
  intro s t f
  by_contra z
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (by_contra fun y => z (mem_homogeneous_monomial_circuit_1 hg s t y) : H.wt s - H.wt t ∈ AddSubgroup.zmultiples (H.wt i))
  have shifted_commutator_sandwich_eq_zero := congrArg (· ⬝ᵥ ν) hk
  simp only [smul_dotProduct, sub_dotProduct, c.two, smul_eq_mul] at shifted_commutator_sandwich_eq_zero
  have evr_100 := c.norm_sq_mul_pow_le_sum_of_squares s
  have blm_100 := c.norm_sq_mul_pow_le_sum_of_squares t
  have polynomial_comparison := congrFun (congrFun mul_pow_add_sq_le s) t
  rw [neg_mul, Matrix.neg_apply, mul_diagonal, diagonal_mul] at polynomial_comparison
  refine z (((small γ (k := H.wt s ⬝ᵥ ν + H.wt t ⬝ᵥ ν) (fun y => f ?_) (by omega) (by omega)).mul
    (IsUnit.of_mul_eq_one (a := p) (-(a * b)) (by linear_combination -e))).mul_right_eq_zero.1 ?_)
  · rw [reflection_apply_1, show H.wt t ⬝ᵥ ν = -k by omega, neg_smul, hk]; abel
  · push_cast; linear_combination polynomial_comparison

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
