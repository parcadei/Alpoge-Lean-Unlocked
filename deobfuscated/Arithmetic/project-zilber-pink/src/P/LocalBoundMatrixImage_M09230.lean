import P.IntegralFieldRealization_M54443
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

theorem prime_pow_eq_of_square_zero_perturbation {B : Type} [Ring B] [Algebra R B] {p : ℕ} (hp : p.Prime) (abv_100 : 6 ≤ p) {ε : R} (e1 : ε * ε = 0) (e2 : p * ε = 0) {N : B}
    (h : N ^ 3 = 0) (Y : B) : (N + ε • Y + 1) ^ p = (N + 1) ^ p := by
  have k : ∀ m : ℕ, ∃ W, (N + ε • Y) ^ m = N ^ m + ε • W := fun m => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨W, e⟩ := ih
      exact ⟨N ^ m * Y + W * (N + ε • Y), by rw [pow_succ, e, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, ← pow_succ, add_assoc, ← smul_add]⟩
  rw [(Commute.one_right _).add_pow, (Commute.one_right _).add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [one_pow, mul_one, mul_one]
  by_cases m0 : m = 0
  · rw [m0, pow_zero, pow_zero]
  by_cases m1 : m < p
  · obtain ⟨W, e⟩ := k m
    obtain ⟨c, f⟩ := hp.dvd_choose_self m0 m1
    rw [e, add_mul, ← nsmul_eq_mul' (ε • W), ← smul_assoc, nsmul_eq_mul, f, Nat.cast_mul (α := R), mul_right_comm, e2, zero_mul, zero_smul,
      add_zero]
  · obtain ⟨W, e⟩ := k 3
    rw [pow_eq_zero_of_le (by omega) h, pow_eq_zero_of_le (show 3 + 3 ≤ m by omega) (by
      rw [pow_add, e, h, zero_add, smul_mul_smul_comm, e1, zero_smul])]
theorem root_element_pow (γ : PairedRepresentationBounds H R) (hi : H.wt i ≠ 0) (a : R) (k : ℕ) : x H i a ^ k = x H i (k * a) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, root_element_zero]
  | succ k ih => rw [pow_succ, ih, γ.root_subgroup_add hi, Nat.cast_succ, add_mul, one_mul]
theorem root_element_sub_one_cube_eq_zero (γ : PairedRepresentationBounds H R) (hi : H.wt i ≠ 0) (a : R) : (x H i a - 1) ^ 3 = 0 := by
  rw [show x H i a - 1 = ad H.L R (Pi.single i 1) * (a • 1 + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1)) by
    rw [x, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← pow_two, add_assoc, add_sub_cancel_left],
    (((Commute.one_right _).smul_right a).add_right ((Commute.refl _).smul_right _)).mul_pow, γ.mem_of_coordinate_extension i hi, zero_mul]
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') {S : Submonoid (transform_compatible n R)}
theorem map_matrix_mem_transform (h : g ∈ T H A) : φ.mapMatrix g ∈ T H ⊤ :=
  cubic_splitting_bound (M := (T H ⊤).comap φ.mapMatrix) (fun ν u _ _ => show φ.mapMatrix _ ∈ _ from map_end_pow_apply (H := H) φ ν u ▸ unit_parameter_mem_top ν _) h
theorem SeparatedWeightBounds.mem_of_map_matrix_eq_one_1 (γ : SeparatedWeightBounds H R) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S) (h : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) (e : φ.mapMatrix g = 1) :
    g ∈ S := by
  obtain ⟨s, nd, -, hs⟩ := smooth_exterior_expression (H := H) (arithmetic_function_family_of_intertwining Λ ν 0)
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.toPairedRepresentationBounds.addition_formula_derivatives (presentation_add_mem Λ) nd hs ((mem_padic_subfield_top_iff γ.toPairedRepresentationBounds).1 h)
  rw [map_coordinate_matrix_3 _ γ.two] at e
  have := ((γ.map φ).toPairedRepresentationBounds.addition_formula_derivatives (presentation_add_mem Λ) nd hs (one_mem _)).unique ⟨fun i p => by rw [a1 i p, map_zero], e.symm⟩ ⟨fun _ _ => rfl, (map_eq_zero_of_condition s).symm⟩
  exact list_product_mem fun i p => k i _ (ne_zero_of_mem_transport ((hs i).1 p)) ((hs i).1 p).1 (congrFun this i)
theorem SeparatedWeightBounds.local_bound_matrix_image [IsLocalRing R] [Nontrivial R'] (γ : SeparatedWeightBounds H R) (exi_138 : finite_matrix_condition_1 H R Λ) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S)
    (t : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ S) (h : g ∈ G H Λ ⊤) (e : φ.mapMatrix g = 1) : g ∈ S := by
  have γ' := γ.map φ
  obtain ⟨g', -, f⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds h
  obtain ⟨u, a1, u', a2, m, a3, rfl⟩ := exi_138 1 g h (is_unit_lead_of_mul_eq_one f fun a b c z => (z.map φ).ne_zero
    ((exists_uniform_residue_bound e a b).trans (one_apply_ne fun y => by simp [y] at c)))
  have le_one_sub_inv_mul := mem_torus_of_bounded_product (bounded_product_of_standard γ.exists_uniformization_lattice) a3
  have evr_100 : φ.mapMatrix u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-1) := map_matrix_mem_unipotent φ γ.two a1
  have blm_100 : φ.mapMatrix u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ 1 := map_matrix_mem_unipotent φ γ.two a2
  obtain ⟨v, v1, v2⟩ := exists_right_inverse γ'.toPairedRepresentationBounds evr_100
  rw [map_mul, map_mul, mul_assoc] at e
  have e1 : v * 1 = φ.mapMatrix m * φ.mapMatrix u' := by rw [← e, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul]
  have e2 := γ'.sta_101 assemble_one_eq_one (by rw [one_mul, mul_one, projection_idempotent]) (mem_group_of_mem_torus (map_matrix_mem_transform φ le_one_sub_inv_mul)) (rational_adjoint_span_of_mem (map_matrix_mem_transform φ le_one_sub_inv_mul)) v1 blm_100 e1
  rw [← e2, mul_one, one_mul] at e1
  have spe_100 := eq_one_of_opposite_weights γ'.toPairedRepresentationBounds blm_100 (e1 ▸ v1)
  rw [← e2, spe_100, mul_one, mul_one] at e
  exact mul_mem (mul_mem (γ.mem_of_map_matrix_eq_one_1 φ k a1 e) (t m le_one_sub_inv_mul e2.symm)) (γ.mem_of_map_matrix_eq_one_1 φ k a2 spe_100)
end
theorem matrix_congruent_iff_map_eq {I : Ideal R} : coordinate_integrality_condition_1 I g g' ↔ (Ideal.Quotient.mk I).mapMatrix g = (Ideal.Quotient.mk I).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (exists_uniform_residue_bound h a b)⟩
theorem map_prime_pow_of_root_congruence (γ : SeparatedWeightBounds H R) {R' : Type} [CommRing R'] (ψ : R →+* R') {p : ℕ} (hp : p.Prime) (abv_100 : 6 ≤ p) {ε a : R} (e1 : ψ ε * ψ ε = 0)
    (e2 : p * ψ ε = 0) (hi : H.wt i ≠ 0) (h : coordinate_integrality_condition_1 (Ideal.span {ε}) (x H i a) g) : ψ.mapMatrix (g ^ p) = ψ.mapMatrix (x H i (p * a)) := by
  choose Y hY using fun a b => Ideal.mem_span_singleton.1 (h a b)
  have e : ψ.mapMatrix g = x H i (ψ a) - 1 + ψ ε • ψ.mapMatrix (-of Y) + 1 := by
    rw [add_right_comm, sub_add_cancel, ← map_matrix_generator ψ γ.two]
    ext b c
    show ψ (g b c) = ψ (x H i a b c) + ψ ε * ψ (-Y b c)
    rw [← map_mul, ← map_add, mul_neg, ← hY, Matrix.sub_apply]
    congr 1; ring
  rw [map_pow, e, prime_pow_eq_of_square_zero_perturbation hp abv_100 e1 e2 (root_element_sub_one_cube_eq_zero (γ.map ψ).toPairedRepresentationBounds hi _), sub_add_cancel, ← map_matrix_generator ψ γ.two, ← map_pow, root_element_pow γ.toPairedRepresentationBounds hi]
theorem SeparatedWeightBounds.canonical_height_criterion [IsLocalRing R] (γ : SeparatedWeightBounds H R) (exi_138 : finite_matrix_condition_1 H R Λ) {p : ℕ} (hp : p.Prime) (abv_100 : 6 ≤ p) (nu : ¬IsUnit (p : R))
    {S : Submonoid (transform_compatible n R)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (j : ℕ)
    (h : ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, coordinate_integrality_condition_1 (Ideal.span {(p : R) ^ (j + 1)}) g s) (hg : g ∈ G H Λ ⊤) :
    ∃ s ∈ S, coordinate_integrality_condition_1 (Ideal.span {(p : R) ^ (j + 1 + 1)}) g s := by
  obtain ⟨s, s1, s2⟩ := h g hg
  obtain ⟨s', mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds (h1 s1)
  haveI : Nontrivial (R ⧸ Ideal.span {(p : R) ^ (j + 1)}) := Ideal.Quotient.nontrivial_iff.2 fun z =>
    nu ((isUnit_pow_iff j.succ_ne_zero).1 (Ideal.span_singleton_eq_top.1 z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1 + 1)}) := ⟨_, rfl⟩
  have z : (p : R ⧸ _) * ψ ((p : R) ^ (j + 1)) = 0 := by
    rw [← map_natCast ψ, ← map_mul, ← pow_succ', hψ, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  suffices key : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1)}) a = 0 →
      x H i a ∈ (S.map ψ.mapMatrix).comap ψ.mapMatrix by
    obtain ⟨r, r1, r2⟩ := γ.local_bound_matrix_image _ exi_138 key (fun t a _ => ⟨t, h2 a, rfl⟩) (mul_mem mul_vec_eq_zero_of_det_ne_zero hg) (by
      rw [map_mul, matrix_congruent_iff_map_eq.1 s2, ← map_mul, mul_eq_one_comm.1 determinant_product_equations_of_pos, map_one])
    exact ⟨_, mul_mem s1 r1, matrix_congruent_iff_map_eq.2 (by rw [← hψ, map_mul, r2, ← map_mul, ← mul_assoc, determinant_product_equations_of_pos, one_mul])⟩
  intro i a p1 p2 projection_eq_of_bracket_eq_zero
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 projection_eq_of_bracket_eq_zero)
  obtain ⟨r, r1, r2⟩ := h _ (root_element_mem_1 (a := p ^ j * b) p1 p2 trivial)
  refine ⟨r ^ p, pow_mem r1 p, (map_prime_pow_of_root_congruence γ ψ hp abv_100 ?_ z p1 r2).trans (congrArg (fun a => ψ.mapMatrix (x H i a)) (by ring))⟩
  have : ψ ((p : R) ^ (j + 1)) = ψ ((p : R) ^ j) * p := by rw [← map_natCast ψ p, ← map_mul]; exact congrArg ψ (pow_succ _ _)
  exact (congrArg (· * _) this).trans ((mul_assoc _ _ _).trans (mul_eq_zero_of_right _ z))

theorem prime_field_criterion_of_minor_bound (exi_138 : eventual_linear_change_height_criterion) : weighted_irreducibility_automorphism_condition := fun n l H σ => by
  obtain ⟨c, hc⟩ := exists_factorial_weight_bound exi_138 σ
  refine ⟨c + 5, by omega, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, coordinate_integrality_condition_1 (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.canonical_height_criterion (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
