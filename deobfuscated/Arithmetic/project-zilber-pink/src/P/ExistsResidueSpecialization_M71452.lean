import P.PartialDerivativeRelations_M48136
import P.ExistsUniformValuationBoundOfIsAlgebra_M66892
import P.LocalBoundMatrixImage_M09230
import P.SumSqNormInnerMatrixMulVecEq_M76673
import P.ZeroFreePolydiscIffRingBifiltration_M29731
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : IntegralLieBracketBasis l}

theorem finite_field_submonoid_criterion {F : Type} [Field F] [Finite F] (admissible_polynomial_family_estimate : finite_matrix_condition_10 F) {u : Fˣ} (hu : 16 < orderOf u) (γ : SeparatedWeightHypotheses H F) (δ : SeparatedWeightBounds H F) {k : Type} [Field k] (χ : F →+* k)
    {S : Submonoid (transform_compatible n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (hi : H.wt i ≠ 0) {π : transform_compatible n k} (pc : ∀ y, Commute π (ad H.L k y))
    (pi : π *ᵥ Pi.single i 1 = Pi.single i 1) {uniform_polynomial_criterion : Set (Fin n)} (def_101 : ∀ b ∈ uniform_polynomial_criterion, π *ᵥ Pi.single b 1 = 0)
    (ist_100 : ∀ b, H.wt b ≠ 0 → b ∉ uniform_polynomial_criterion → π *ᵥ Pi.single b 1 = Pi.single b 1) {g} (hg : g ∈ S)
    (cm : ∀ ν u, H.wt i ⬝ᵥ ν = 0 → (∀ b ∈ uniform_polynomial_criterion, H.wt b ⬝ᵥ ν = 0) → g * H.exists_uniform_valuation_bound_of_is_algebraic ν u = H.exists_uniform_valuation_bound_of_is_algebraic ν u * g)
    {v : complex_coordinate_condition n k} {z : k} (v0 : v ≠ 0) (complex_coordinate_components : π *ᵥ v = v) (wed_100 : χ.mapMatrix g *ᵥ v = z • v) (hz : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  classical
  have γ' := γ.map χ
  have pa : ∀ y, ad H.L k (π *ᵥ y) = π * ad H.L k y := fun y => Matrix.ext_of_mulVec_single fun b => by
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap y, mulVec_neg]
  have z0 : ∀ {a a' m ν}, InvariantPolynomialCorrespondence H a a' m ν → π *ᵥ Pi.single a 1 = Pi.single a 1 → ∀ b ∈ uniform_polynomial_criterion, H.wt b ⬝ᵥ ν = 0 := fun {a a' m ν} c e b f => by
    obtain ⟨q, hq, paired_splitting_comparison⟩ := γ'.weighted_product_bound (γ'.homogeneous_triple_comparison c)
    have e1 := pa (Pi.single a 1)
    have e2 := c.exists_uniform_witnesses γ'.toPairedRepresentationBounds hq (single_mem_weight_space b)
    rw [e] at e1
    rw [e1, mulVec_mulVec, mul_assoc, ((pc _).mul_right (pc _)).eq, (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec _ _ π, def_101 b f, mulVec_zero, mulVec_zero,
      mulVec_zero, zero_add] at e2
    exact by_contra fun t => ((binary_lie_comparison_property.small γ'.toPairedRepresentationBounds t (by have := c.norm_sq_mul_pow_le_sum_of_squares b; omega) (by have := c.norm_sq_mul_pow_le_sum_of_squares b; omega)).mul paired_splitting_comparison).ne_zero (by simpa using congrFun e2 b)
  obtain ⟨j, m, ν, c⟩ := γ.exists_uniformization_lattice.lie_compatible_of_orthogonal_splitting hi
  have pj := ist_100 j c.coroot_bracket_basis fun f => by have := z0 c pi j f; have := c.deriv_eq_sub_base_value; omega
  let A := AddSubgroup.zmultiples (H.wt i)
  have hA : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ A ↔ a = i ∨ a = j) := fun a f => ⟨fun ⟨s, e⟩ => by
    have := c.norm_sq_mul_pow_le_sum_of_squares a
    rw [← e, smul_dotProduct, c.two, smul_eq_mul] at this
    obtain rfl | rfl | rfl : s = 1 ∨ s = -1 ∨ s = 0 := by omega
    exacts [.inl (H.one _ _ (by simp [← e]) f), .inr (H.one _ _ (by simp [← e, c.exi_106]) f), (f (by simp [← e])).elim],
    by rintro (rfl | rfl); exacts [AddSubgroup.mem_zmultiples _, c.exi_106 ▸ neg_mem (AddSubgroup.mem_zmultiples _)]⟩
  let B := U H (⊤ : Subring F) (H.wt '' uniform_polynomial_criterion)
  have bi : ∀ {P : transform_compatible n F → Prop}, P 1 → (∀ b ∈ uniform_polynomial_criterion, ∀ s, P (x H b s)) → (∀ a b, P a → P b → P (a * b)) → ∀ y ∈ B, P y :=
    fun a b d y => binary_lie_comparison_property.unipotent_induction a (fun e f ⟨q, r, s⟩ t _ => b e (H.one _ _ s.symm f ▸ r) t) d
  have galois_valuation_estimate : ∀ a ∈ G H A ⊤, ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y' := fun a => binary_lie_comparison_property.group_generator_induction (P := fun a => ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y')
    (fun u _ y f => (binary_lie_comparison_property.torus_normalizes_unipotent (binary_lie_comparison_property.unit_parameter_mem_torus u⁻¹) f).imp fun y' e => ⟨e.1, by
      rw [← one_mul y, ← binary_lie_comparison_property.germ_inverse_identities (H := H) u, mul_assoc _ _ y, e.2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (binary_lie_comparison_property.germ_inverse_identities u), mul_one]⟩)
    (fun a f e s _ y t => ⟨y, t, bi (P := fun y => Commute y (x H a s)) (Commute.one_left _) (fun b q r => by
      have e1 := pa (Pi.single a 1)
      have e2 := pa (Pi.single b 1)
      rw [show π *ᵥ Pi.single a 1 = Pi.single a 1 from ((hA a f).1 e).elim (fun t => t ▸ pi) fun t => t ▸ pj] at e1
      rw [def_101 b q, ad_zero_2] at e2
      have : Commute (ad H.L k (Pi.single b 1)) (ad H.L k (Pi.single a 1)) := by
        rw [Commute, SemiconjBy, e1, ← mul_assoc, ← (pc _).eq, ← e2, (pc _).eq, mul_assoc, ← e2, mul_zero, zero_mul]
      have := ((Commute.one_right _).add_right (this.smul_right (χ s))).add_right ((this.pow_right 2).smul_right (Ring.inverse 2 * χ s ^ 2))
      refine map_injective χ.injective (show χ.mapMatrix _ = χ.mapMatrix _ from ?_)
      rw [map_mul, map_mul, map_matrix_generator _ γ.two, map_matrix_generator _ γ.two]
      exact ((Commute.one_left _).add_left (this.smul_left _)).add_left ((this.pow_left 2).smul_left _)) (fun _ _ => Commute.mul_left) y t⟩)
    fun a b p q y f => let ⟨s, s1, s2⟩ := p y f; let ⟨t, t1, t2⟩ := q s s1; ⟨t, t1, by rw [← mul_assoc, s2, mul_assoc, t2, mul_assoc]⟩
  have scaled_det_eq_of_mem_span : ∀ {a b s t}, b ∈ G H A ⊤ → s ∈ B → t ∈ B → ∃ r ∈ B, a * s * (b * t) = a * b * r := fun {a b s t} evr_100 s1 t1 =>
    let ⟨r, r1, r2⟩ := galois_valuation_estimate _ evr_100 s s1; ⟨_, mul_mem r1 t1, by rw [mul_assoc, ← mul_assoc s, r2]; simp only [mul_assoc]⟩
  have sum_vanishes_iff_on_uniqueness_sets := (Subring.topEquiv (R := F)).symm
  have := sum_vanishes_iff_on_uniqueness_sets.isLocalRing
  obtain ⟨Λ', l1, exists_square_decomposition_of_quartic⟩ : ∃ Λ', g ∈ G H Λ' ⊤ ∧ ∀ b ∈ Finset.univ, H.wt b ≠ 0 → H.wt b ∈ Λ' → b ∈ uniform_polynomial_criterion ∨ b = i ∨ b = j := by
    generalize (Finset.univ : Finset (Fin n)) = s
    refine Finset.induction_on s ⟨Λ, h1 hg, by simp⟩ fun b s _ ⟨Λ', l1, exists_square_decomposition_of_quartic⟩ => ?_
    by_cases f : H.wt b ≠ 0 → b ∈ uniform_polynomial_criterion
    · exact ⟨Λ', l1, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun a _ => .inl (f a), exists_square_decomposition_of_quartic⟩⟩
    obtain ⟨f1, f2⟩ := Classical.not_imp.1 f
    obtain ⟨_, _, η, d⟩ := γ.exists_uniformization_lattice.lie_compatible_of_orthogonal_splitting f1
    have dt : ∀ a, H.wt a ⬝ᵥ ((2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) = 2 * H.wt a ⬝ᵥ η - H.wt i ⬝ᵥ η * H.wt a ⬝ᵥ ν := fun a => by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨d1, d2⟩ := d.norm_sq_mul_pow_le_sum_of_squares i
    refine ⟨_, ValuedPolynomialModules.mem_weight_subgroup_of_block_diagonal (ν := (2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) (γ.map sum_vanishes_iff_on_uniqueness_sets.toRingHom) (δ.map sum_vanishes_iff_on_uniqueness_sets.toRingHom) l1 fun q r t => by_contra fun o => t ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨fun _ t => .inr ?_, fun a q r t => exists_square_decomposition_of_quartic a q r t.1⟩⟩
    · have := congrFun₂ (cm _ u (by rw [dt, c.two]; ring) fun a t => by rw [dt, z0 c pi a t, z0 d (ist_100 b f1 f2) a t]; simp) q r
      rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, diagonal_mul, mul_comm] at this
      refine sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (orderOf_dvd_sub_iff_zpow_eq_zpow.2 (Units.ext (mul_right_cancel₀ o this)).symm) ?_)
      have := c.norm_sq_mul_pow_le_sum_of_squares q; have := c.norm_sq_mul_pow_le_sum_of_squares r; have := d.norm_sq_mul_pow_le_sum_of_squares q; have := d.norm_sq_mul_pow_le_sum_of_squares r
      rw [dt, dt]
      generalize H.wt i ⬝ᵥ η = e at *
      interval_cases e <;> omega
    · have t1 := (dt b).symm.trans (binary_lie_comparison_property.mem_orthogonal_top_iff.1 t).2
      have := c.norm_sq_mul_pow_le_sum_of_squares b
      rw [d.two] at t1
      obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ : H.wt b ⬝ᵥ ν = 2 ∧ H.wt i ⬝ᵥ η = 2 ∨ H.wt b ⬝ᵥ ν = -2 ∧ H.wt i ⬝ᵥ η = -2 := by
        generalize H.wt i ⬝ᵥ η = e at *
        interval_cases e <;> omega
      exacts [.inl (γ.exists_uniformization_lattice.exists_bounded_integral_realization c d e1 e2), .inr (γ.exists_uniformization_lattice.exists_bounded_integral_realization c.symm d (by simp [e1]) (by simp [c.exi_106, e2]))]
  obtain ⟨g, a1, y, mixed_anticommutator_eq_scaled_delta, rfl⟩ := binary_lie_comparison_property.group_generator_induction (P := fun g => ∃ a ∈ G H A ⊤, ∃ y ∈ B, g = a * y)
    (fun t _ => ⟨_, mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_torus t), 1, one_mem _, (mul_one _).symm⟩)
    (fun b q r s _ => (exists_square_decomposition_of_quartic b (Finset.mem_univ b) q r).elim (fun f => ⟨1, one_mem _, _, root_element_mem q (Set.mem_image_of_mem _ f) trivial, (one_mul _).symm⟩)
      fun f => ⟨_, root_element_mem_1 q ((hA b q).2 f) trivial, 1, one_mem _, (mul_one _).symm⟩)
    (by rintro _ _ ⟨a, a1, s, s1, rfl⟩ ⟨b, evr_100, t, t1, rfl⟩; exact ⟨_, mul_mem a1 evr_100, scaled_det_eq_of_mem_span evr_100 s1 t1⟩) l1
  obtain ⟨w, hw⟩ := γ.two
  rw [map_mul, ← mulVec_mulVec, bi (P := fun y => χ.mapMatrix y *ᵥ v = v) (by rw [map_one, one_mulVec]) (fun b q s => by
    have : ad H.L k (Pi.single b 1) *ᵥ v = 0 := by rw [← complex_coordinate_components, mulVec_mulVec, ← (pc _).eq, ← pa, def_101 b q, ad_zero_2, zero_mulVec]
    rw [map_matrix_generator _ γ.two]
    simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero, one_mulVec])
    (fun a b p q => by rw [map_mul, ← mulVec_mulVec, q, p]) y mixed_anticommutator_eq_scaled_delta] at wed_100
  obtain ⟨-, r, r1, s1⟩ := matrix_comparison_of_valuative_condition γ δ c hA admissible_polynomial_family_estimate (S := ⟨⟨{a | a ∈ G H A ⊤ ∧ ∃ y ∈ B, a * y ∈ S}, fun {a b} ⟨a1, s, s1, s2⟩ ⟨evr_100, t, t1, t2⟩ =>
      let ⟨r, r1, r2⟩ := scaled_det_eq_of_mem_span (a := a) evr_100 s1 t1; ⟨mul_mem a1 evr_100, r, r1, r2 ▸ mul_mem s2 t2⟩⟩, one_mem _, 1, one_mem _, mul_mem (one_mem S) (one_mem S)⟩)
    (fun _ a => a.1) (fun t a => ⟨mem_group_of_mem_torus a, 1, one_mem _, mul_mem (h2 a) (one_mem S)⟩) χ ⟨a1, y, mixed_anticommutator_eq_scaled_delta, hg⟩ v0 wed_100 hz (a / 3)
  obtain ⟨r', -, add_le_mul_add_div, -⟩ := γ.exists_right_inverse r1
  have e := binary_lie_comparison_property.mul_reverse_mul_eq_one (binary_lie_comparison_property.root_element_mul_neg γ.toPairedRepresentationBounds hi (a / 3)) add_le_mul_add_div
  have := mul_mem (mul_mem (mul_mem (h2 (binary_lie_comparison_property.unit_parameter_mem_top ν w)) s1) (h2 (binary_lie_comparison_property.unit_parameter_mem_top (-ν) w))) (inverse_mem_finite_submonoid s1 e (mul_eq_one_comm.1 e))
  rwa [← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic ν w), torus_root_commutation, mul_assoc _ _ r,
    (bi (P := Commute (H.exists_uniform_valuation_bound_of_is_algebraic ν w)) (Commute.one_right _) (fun b q s => by
      rw [Commute, SemiconjBy, torus_root_commutation, z0 c pi b q, _root_.zpow_zero, Units.val_one, one_mul]) (fun _ _ => Commute.mul_right) r r1).eq,
    mul_assoc (x H i _), mul_assoc r, binary_lie_comparison_property.rpow_two_div_eq, mul_one, mul_assoc, ← mul_assoc r, add_le_mul_add_div, one_mul, γ.root_subgroup_add hi, c.two, zpow_ofNat, Units.val_pow_eq_pow_val, hw,
    show (2 : F) ^ 2 * (a / 3) + -(a / 3) = a by have := γ.three.ne_zero; field_simp; ring] at this

structure RegularPrimeEndomorphism (p : ℕ) {W : Type} [CommRing W] [IsLocalRing W] (σ : W →+* W) : Prop where
  hp : p.Prime
  reg : IsRegular (p : W)
  max : maximalIdeal W = .span {(p : W)}
  fr : RankedValueSpace.Lift p σ
theorem regular_prime_endomorphism (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) {p} (e : RankedValueSpace.Loc p) : RegularPrimeEndomorphism p e.valuation_ring_endomorphism :=
  let ⟨⟨_, _, a⟩, b, _, c, _⟩ := exists_bounded_degree_coefficients.2 p e
  ⟨e.v.hp.1, b.1, a.trans (congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (by simp)))), c⟩
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
instance eq_locus_subtype_local_hom : IsLocalHom (σ.eqLocus (.id W)).subtype := ⟨fun a h => let ⟨b, e⟩ := h.exists_right_inv
  IsUnit.of_mul_eq_one ⟨b, h.mul_left_cancel ((congrArg (· * σ b) a.2.symm).trans (by rw [← map_mul]; exact (congrArg σ e).trans ((map_one σ).trans e.symm)))⟩
    (Subtype.ext e)⟩
instance : IsLocalRing (σ.eqLocus (.id W)) := (σ.eqLocus (.id W)).subtype.domain_isLocalRing
theorem RegularPrimeEndomorphism.exists_residue_specialization (w : RegularPrimeEndomorphism p σ) {a : W} : residue W a = 0 ↔ (p : W) ∣ a := by rw [residue_eq_zero_iff, w.max, Ideal.mem_span_singleton]
theorem RegularPrimeEndomorphism.factorial_mem_prime_of_log_norm_bound (w : RegularPrimeEndomorphism p σ) {c : ℕ} (h : c < p) : IsUnit (c.factorial : σ.eqLocus (.id W)) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField W) (w.hp.coprime_factorial_of_lt h)
  refine isUnit_of_map_unit ((residue W).comp (Subring.subtype _)) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue W) p, w.exists_residue_specialization.2 dvd_rfl, mul_zero, zero_add, ← map_natCast ((residue W).comp (σ.eqLocus (.id W)).subtype)] at e
theorem RegularPrimeEndomorphism.galois_prime_set_estimate (w : RegularPrimeEndomorphism p σ) (j : ℕ) {a : σ.eqLocus (.id W)} (h : (p : W) ^ j ∣ a.1) : (p : σ.eqLocus (.id W)) ^ j ∣ a :=
  let ⟨b, e⟩ := h; ⟨⟨b, (w.reg.pow j).left (by simpa [e] using (a.2 : σ a = a))⟩, Subtype.ext (by simpa using e)⟩
theorem RegularPrimeEndomorphism.residue_factors_through_zmod [Fact p.Prime] (w : RegularPrimeEndomorphism p σ) : ∃ (ψ : σ.eqLocus (.id W) →+* ZMod p) (χ : ZMod p →+* ResidueField W),
    χ.comp ψ = (residue W).comp (Subring.subtype _) := by
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue W) p).symm.trans (w.exists_residue_specialization.2 dvd_rfl))
  let χ := ZMod.castHom (dvd_refl p) (ResidueField W)
  let e := RingEquiv.ofBijective χ.rangeRestrict ⟨fun _ _ h => χ.injective (congrArg Subtype.val h), χ.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (((residue W).comp (Subring.subtype _)).codRestrict _ fun a => (bot_le : ⊥ ≤ χ.fieldRange)
    ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (by
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub]
      have := w.fr a
      rw [show σ a = a from a.2] at this
      exact w.exists_residue_specialization.2 (Ideal.mem_span_singleton.1 this)))), χ,
    RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem exists_fixed_locus_descent (γ : SeparatedWeightHypotheses H (σ.eqLocus (.id W))) (δ : SeparatedWeightBounds H (σ.eqLocus (.id W))) {g : transform_compatible n W} (hg : g ∈ G H Λ ⊤) (e : g.map σ = g) :
    ∃ g₀ ∈ G H Λ ⊤, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := by
  have γ' := γ.map (Subring.subtype _)
  obtain ⟨g, rfl⟩ : ∃ g₀, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := ⟨of fun a b => ⟨g a b, congrFun₂ e a b⟩, rfl⟩
  obtain ⟨g', e'⟩ := ((isUnit_iff_isUnit_det g).2 (isUnit_of_map_unit (Subring.subtype _) _ (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 (γ'.product_automorphism_of_fixed_vectors hg).1))).exists_right_inv
  have s := mem_circuit_of_map_matrix_injective _ (Subring.subtype_injective _) (γ'.generated_le_weight_submonoid hg).2
  exact ⟨g, γ.lift δ (residue _) residue_surjective (binary_lie_comparison_property.parabolic_automorphism_of_map (γ'.generated_le_weight_submonoid hg).1) e' s (circuit_mem_of_equiv e' s)
    (ValuedPolynomialModules.height_bound_of_embedding_conjugacy ⟨γ.map (residue _), δ.map (residue _)⟩ (ResidueField.map (Subring.subtype _)) (map_matrix_mem_top (residue W) γ'.two hg)), rfl⟩
theorem subtype_matrix_mem_solution_set (γ : SeparatedWeightHypotheses H (σ.eqLocus (.id W))) {μ g} (hg : g ∈ G H (homogeneous_pullback_vanishing ⊤ μ) ⊤) : (σ.eqLocus (.id W)).subtype.mapMatrix g ∈ period_coordinate_list.satisfies_polynomial_system H μ σ :=
  ⟨map_matrix_mem_top _ γ.two hg, Matrix.ext fun a b => (g a b).2⟩
theorem separated_weight_comparison [IsDomain W] (w : RegularPrimeEndomorphism p σ) (hp : 17 < p) (γ : SeparatedWeightHypotheses H (σ.eqLocus (.id W))) (δ : SeparatedWeightBounds H (σ.eqLocus (.id W))) {μ k} {S : Submonoid (transform_compatible n W)}
    (h1 : ↑S ⊆ period_coordinate_list.satisfies_polynomial_system H μ σ) (h2 : ∀ g ∈ period_coordinate_list.satisfies_polynomial_system H μ σ, period_coordinate_list.val_166 p k g 1 ∨ g ∈ T H ⊤ → g ∈ S) (h3 : ∀ i, H.wt i ≠ 0 → H.wt i ⬝ᵥ μ = 0 → ∃ h ∈ S, ∃ π,
      period_coordinate_list.AuxiliaryHypotheses H π i ∧ (∀ ν (u : Wˣ), period_coordinate_list.bounded_linear_family H π i ν → σ u = u → period_coordinate_list.val_166 p 1 (h * H.exists_uniform_valuation_bound_of_is_algebraic ν u) (H.exists_uniform_valuation_bound_of_is_algebraic ν u * h)) ∧ ∃ (x : W) (v : _),
        IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : W) ∣ (h *ᵥ v - x • v) j) : ↑S = period_coordinate_list.satisfies_polynomial_system H μ σ := by
  have := Fact.mk w.hp
  obtain ⟨ψ, χ, q⟩ := w.residue_factors_through_zmod
  let ι := (σ.eqLocus (.id W)).subtype
  have weighted_polynomial_degree : Function.Injective (ι.mapMatrix (m := Fin n)) := map_injective (Subring.subtype_injective _)
  have com_109 : ∀ a, ψ a = 0 ↔ (p : W) ∣ ι a := fun a => by rw [← w.exists_residue_specialization, ← map_eq_zero χ]; exact Eq.congr_left (RingHom.congr_fun q a)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have sj := ZMod.ringHom_surjective ψ
  have : IsLocalHom ψ := IsLocalHom.of_surjective ψ sj
  have s1 : S.comap ι.mapMatrix ≤ G H (homogeneous_pullback_vanishing ⊤ μ) ⊤ := fun g a => let ⟨_, b, d⟩ := exists_fixed_locus_descent γ δ (h1 a).1 (h1 a).2; weighted_polynomial_degree d ▸ b
  have s2 : T H ⊤ ≤ S.comap ι.mapMatrix := fun g a => h2 _ (subtype_matrix_mem_solution_set γ (mem_group_of_mem_torus a)) (.inr (map_matrix_mem_transform ι a))
  have mul_vec_eq_zero_of_det_ne_zero := (le_map_matrix_of_local_hom ψ sj).trans (Submonoid.monotone_map s2)
  have determinant_product_equations_of_pos : G H (homogeneous_pullback_vanishing ⊤ μ) ⊤ ≤ (S.comap ι.mapMatrix).map ψ.mapMatrix := sup_le mul_vec_eq_zero_of_det_ne_zero (root_submonoid_le fun i hi b a _ => by
    obtain ⟨h, a1, π, ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩, a2, z, v, map_zeta_ratio_inv_action, ⟨t, determinant_product_equations_of_fintype⟩, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := h3 i hi b.2
    obtain ⟨h, -, rfl⟩ := exists_fixed_locus_descent γ δ (h1 a1).1 (h1 a1).2
    have sg : ∀ b, (residue W).mapMatrix π *ᵥ Pi.single b 1 = residue W ∘ (π *ᵥ Pi.single b 1) := fun b => by ext; simp
    have h_loc_10991 : ∀ b : Fin n, residue W ∘ Pi.single b 1 = Pi.single b 1 := fun b => by ext; simp [Pi.single_apply, apply_ite (residue W)]
    refine finite_field_submonoid_criterion (MatrixReduction.prime_matrix_reduction p (by omega)) (by rw [hu, Nat.card_eq_fintype_card, ZMod.card_units]; omega) (γ.map ψ) (δ.map ψ) χ (by rintro _ ⟨g, a, rfl⟩; exact map_matrix_mem_top ψ γ.two (s1 a)) mul_vec_eq_zero_of_det_ne_zero hi (π := (residue W).mapMatrix π)
      (fun y => ?_) (by rw [sg, projection_eq_of_bracket_eq_zero, h_loc_10991]) (uniform_polynomial_criterion := {b | π *ᵥ Pi.single b 1 = 0}) (fun b f => by rw [sg, f]; ext; simp) (fun b f t => ?_) ⟨h, a1, rfl⟩
      (fun ν u f t => ?_) (v := residue W ∘ v) (z := residue W z) (fun f => (determinant_product_equations_of_fintype.map (residue W)).ne_zero (congrFun f t)) (by rw [map_mul_vec, unit_equation_ratio_height_le])
      (funext fun b => ?_) (fun ⟨y, f⟩ => (map_zeta_ratio_inv_action.map (residue W)).ne_zero (by
        rw [map_sub, map_pow, pow_mul, ← f, ← map_pow, ZMod.pow_card_sub_one_eq_one y.ne_zero, map_one, map_one, sub_self])) a
    · obtain ⟨y, rfl⟩ := (residue_surjective (R := W)).comp_left y
      exact map_matrix_ad (H := H) (residue W) y ▸ (p2 y).map (residue W).mapMatrix
    · obtain ⟨y, d, hd, -, -, d2⟩ := (γ.map ι).derivation_frame_base_change
      have c1 := binary_lie_comparison_property.homogeneous_gradient_estimate (g := π) (i := b) (j := b) fun r o => (d2 r b fun u => o (H.one _ _ u.symm f).symm).mul_right_eq_zero.1 (by
        have := congrFun₂ (p2 y).eq r b
        rw [hd, mul_diagonal, diagonal_mul] at this
        linear_combination -this)
      have c2 := congrFun (congrArg (π *ᵥ ·) c1) b
      simp only [mulVec_mulVec, p1, mulVec_smul] at c2
      rw [sg, c1, mul_left_cancel₀ (a := π b b) (fun o => t (show _ = _ by rw [c1, o, zero_smul])) (show π b b * π b b = π b b * 1 by simpa using c2.symm),
        one_smul, h_loc_10991]
    · obtain ⟨u, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom ψ sj this u
      have := a2 ν (Units.map (ι : σ.eqLocus (.id W) →* W) u) ⟨f, t⟩ u.1.2
      rw [← map_end_pow_apply, ← map_mul, ← map_mul] at this
      refine (map_end_pow_apply ψ ν u ▸ sub_eq_zero.1 ?_ : ψ.mapMatrix h * H.exists_uniform_valuation_bound_of_is_algebraic ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) = H.exists_uniform_valuation_bound_of_is_algebraic ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) * ψ.mapMatrix h)
      rw [← map_mul, ← map_mul, ← map_sub]
      exact Matrix.ext fun r o => (com_109 _).2 (pow_one (p : W) ▸ Ideal.mem_span_singleton.1 (this r o))
    · rw [local_number_field_estimate, q, ← local_number_field_estimate ι, map_mul_vec]
      exact (sub_eq_zero.1 ((map_sub (residue W) _ _).symm.trans (w.exists_residue_specialization.2 (four_tuple_coordinates b)))).trans (map_mul (residue W) z (v b)))
  have det_102 : ∀ j, ∀ g ∈ G H (homogeneous_pullback_vanishing ⊤ μ) ⊤, ∃ s ∈ S.comap ι.mapMatrix, coordinate_integrality_condition_1 (.span {(p : σ.eqLocus (.id W)) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => exact fun g a => let ⟨s, b, d⟩ := determinant_product_equations_of_pos (map_matrix_mem_top ψ γ.two a); ⟨s, b, fun r o => Ideal.mem_span_singleton.2 (w.galois_prime_set_estimate 1 ((pow_one (p : W)).symm ▸
        (com_109 _).1 ((map_sub ψ _ _).trans (sub_eq_zero.2 (congrFun₂ d r o).symm))))⟩
    | succ j ih => exact fun g => δ.canonical_height_criterion (fun ν g => γ.root_coroot_comap_bound δ) w.hp (by omega) (fun u => (u.map ψ).ne_zero (by simp)) s1 s2 j ih
  refine h1.antisymm fun g a0 => ?_
  obtain ⟨g, a, rfl⟩ := exists_fixed_locus_descent γ δ a0.1 a0.2
  obtain ⟨s, b, d⟩ := det_102 k g a
  obtain ⟨s', evr_100, blm_100, def_100⟩ := γ.exists_right_inverse_mem (s1 b)
  rw [← mul_one g, ← def_100, ← mul_assoc, map_mul]
  refine mul_mem (h2 _ (subtype_matrix_mem_solution_set γ (mul_mem a evr_100)) (.inl fun r o => Ideal.mem_span_singleton.2 ?_)) b
  rw [← map_one ι.mapMatrix, ← map_sub]
  have := map_dvd ι ((pow_dvd_pow _ k.le_succ).trans (Ideal.mem_span_singleton.1
    (matrix_congruent_iff_map_eq.2 (by rw [map_mul, matrix_congruent_iff_map_eq.1 d, ← map_mul, blm_100]) r o : (g * s' - 1) r o ∈ _)))
  rwa [map_pow, map_natCast] at this
theorem period_integrality_of_norm (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) : period_coordinate_list.integral_polynomial_condition_11 := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.exists_factorial_unit_threshold_of_std
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((regular_prime_endomorphism exists_bounded_degree_coefficients e).factorial_mem_prime_of_log_norm_bound (by omega))
  exact separated_weight_comparison (regular_prime_endomorphism exists_bounded_degree_coefficients e) (by omega) γ δ

end finite_scale_index.growth_subalgebra
