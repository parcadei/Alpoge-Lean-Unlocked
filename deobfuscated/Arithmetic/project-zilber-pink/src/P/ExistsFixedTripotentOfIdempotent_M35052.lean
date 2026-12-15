import P.IntegralFieldRealization_M54443
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {ρ : K → K} {s : List (Fin n)}
variable (O ϖ ρ) in
def LieRepresentationData (r : ℕ) : Type := {z : K // ρ z = z ∧ ϖ.1 ^ r * z ∈ O.toSubring}
theorem card_lifts_eq_residue_card_pow (d : is_valuation_uniformizer O ϖ) (σ : FilteredRationalSection O.toSubring ρ) (r : ℕ) : Nat.card (LieRepresentationData O ϖ ρ r) = Nat.card (ResidueField O) ^ r := by
  obtain ⟨galois_valuation_estimate, h, e⟩ := d
  haveI : IsPrincipalIdealRing O := ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩
  have p0 := pow_ne_zero r ϖ.ne_zero
  have ne : maximalIdeal O ≠ ⊥ := by
    rw [e, Ne, Ideal.span_singleton_eq_bot]; exact fun z => ϖ.ne_zero (congrArg Subtype.val z)
  refine (Nat.card_eq_of_bijective (fun z : LieRepresentationData O ϖ ρ r => Ideal.Quotient.mk (maximalIdeal O ^ r) ⟨_, z.2.2⟩)
    ⟨fun z z' f => ?_, fun ξ => ?_⟩).trans (cardQuot_pow_of_prime ne)
  · have f := Ideal.Quotient.eq.1 f
    rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at f
    obtain ⟨c, hc⟩ := f
    have hc : ϖ.1 ^ r * z.1 - ϖ.1 ^ r * z'.1 = ϖ.1 ^ r * c.1 := congrArg Subtype.val hc
    rw [← mul_sub, mul_right_inj' p0] at hc
    exact Subtype.ext (z.2.1.symm.trans ((σ.eq _ _ (hc ▸ c.2)).trans z'.2.1))
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    have k : ϖ.1 ^ r * ρ (b.1 / ϖ.1 ^ r) - b.1 = ϖ.1 ^ r * (ρ (b.1 / ϖ.1 ^ r) - b.1 / ϖ.1 ^ r) := by rw [mul_sub, mul_div_cancel₀ _ p0]
    refine ⟨⟨ρ (b.1 / ϖ.1 ^ r), σ.eq _ _ (σ.sub _), ?_⟩, Ideal.Quotient.eq.2 ?_⟩
    · rw [eq_add_of_sub_eq k]; exact add_mem (mul_mem (pow_mem h _) (σ.sub _)) b.2
    · rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨⟨_, σ.sub _⟩, Subtype.ext k⟩
theorem IsUniformizer_1.exists_fixed_tripotent_of_idempotent (φ : IsUniformizer_1 O ϖ) {r : ℤ} (h : 0 < r) {z : O.toSubring} {b} (hb : b ∈ O.toSubring) (e : z.1 = (ϖ ^ r).1 * b) : ¬IsUnit z := fun u => by
  obtain ⟨t, t1, t2⟩ := exists_mul_eq_one_of_is_unit u
  have : (ϖ ^ (-r)).1 ∈ O.toSubring := by
    rw [_root_.zpow_neg, Units.inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, t2] : (ϖ ^ r).1 * (b * t) = 1)]
    exact mul_mem hb t1
  have := (φ.pow _).1 this
  omega
theorem IsUniformizer_1.hol_100 (φ : IsUniformizer_1 O ϖ) {z : O.toSubring} (h : ¬IsUnit z) : (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ O.toSubring := by
  by_cases z0 : z.1 = 0
  · rw [z0, mul_zero]; exact zero_mem _
  obtain ⟨a, e⟩ := isUnit_iff_ne_zero.2 z0
  obtain ⟨r, ε, p, rfl⟩ := φ.fac a
  rw [← e, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
  refine mul_mem ((φ.pow _).2 (by_contra fun f => h (IsUnit.of_mul_eq_one ⟨_, mul_mem ((φ.pow (-r)).2 (by omega)) p.2⟩
    (Subtype.ext ?_)))) p.1
  show z.1 * ((ϖ ^ (-r)).1 * ε⁻¹.1) = 1
  rw [← e, ← Units.val_mul, ← Units.val_mul, _root_.zpow_neg, ← mul_inv, mul_inv_cancel, Units.val_one]
theorem tensor_map_left_injective {M M' : transform_compatible n A} (h : A.subtype.mapMatrix M = A.subtype.mapMatrix M') : M = M' :=
  Matrix.ext fun a b => Subtype.ext (exists_uniform_residue_bound h a b)
theorem lift_eq_zero_of_level_zero (σ : FilteredRationalSection O.toSubring ρ) {r} (h : r = 0) (z : LieRepresentationData O ϖ ρ r) : z.1 = 0 := by
  subst h
  obtain ⟨z, p, q⟩ := z
  exact p.symm.trans ((σ.eq z 0 (by simpa using q)).trans σ.zero)
theorem SeparatedWeightBounds.affine_chart_of_stalk_condition [IsLocalRing A] (γ' : SeparatedWeightBounds H A) {ϖ : Rˣ} {ρ : R → R} (hϖ : ϖ.1 ∈ A)
    (nu : ∀ {r : ℤ}, 0 < r → ∀ {z : A} {b}, b ∈ A → z.1 = (ϖ ^ r).1 * b → ¬IsUnit z)
    (exists_monic_division_degree_bound : ∀ {z : A}, ¬IsUnit z → (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ A) (exi_138 : finite_matrix_condition_1 H A Λ) (σ : FilteredRationalSection A ρ)
    (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ arithmetic_function_family_of_intertwining Λ ν 0) {u y : transform_compatible n A} (hu : u ∈ U H ⊤ {v | v ∈ arithmetic_function_family_of_intertwining Λ μ 0 ∧ 0 < v ⬝ᵥ ν})
    (hy : y ∈ IntegralFieldRealization H _ Λ ν) : ∃ a : complex_coordinate_condition n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧
      (∀ i, (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧ (∀ i, H.wt i ⬝ᵥ μ ≤ 0 → (ϖ ^ (-1 + H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧
      admissible_parameter_pair H Λ A (A.subtype.mapMatrix (u * y) * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * F H s a) := by
  have γ := (γ'.map A.subtype).toPairedRepresentationBounds
  obtain ⟨v, v1, v0, m, m1, v', v2, rfl⟩ := γ'.exists_opposite_weight_factorization exi_138 hy
  have u1 := subtype_map_matrix_mem γ'.two (mul_mem (mem_of_positive_weights hu fun i _ q => ⟨q.1.1, q.2⟩) v1)
  have dot_product_singleton_words := map_mem_generated_group γ'.two m1
  have h1 := (((admissible_pair_of_weight_nonpos hϖ (subtype_map_matrix_mem γ'.two v2) fun i _ p => ⟨p.1, by have := p.2; rw [dotProduct_neg] at this; omega⟩).mul _).trans
    ⟨_, filtration_antitone inf_le_left dot_product_singleton_words, commute_with_weight_operator dot_product_singleton_words (fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (mem_orthogonal_top_iff.1 p).2)) ϖ⟩).mul
      (A.subtype.mapMatrix (u * v))
  have pi := rpow_two_div_eq (H := H) ν ϖ
  obtain ⟨W, tez_100, twm_100⟩ := torus_normalizes_unipotent (unit_parameter_mem_top (-ν) ϖ) (mem_valued_group_top u1)
  have analytic_tensor_entry : H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * W = A.subtype.mapMatrix (u * v) * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ := by
    rw [← mul_one W, ← mul_eq_one_comm.1 pi, ← mul_assoc W, ← twm_100, ← mul_assoc, ← mul_assoc, pi, one_mul]
  obtain ⟨a, a1, a2, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := coeff_residue γ nd hs σ tez_100
  obtain ⟨M, p1, p2⟩ := unipotent_induction (P := fun z => ∃ M : transform_compatible n A, (residue A).mapMatrix M = 1 ∧
    H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * z = A.subtype.mapMatrix M * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) ⟨1, map_one _, by rw [map_one, one_mul, mul_one]⟩
    (fun i _ q b r => ⟨x H i ⟨_, mul_mem (nonnegative_zpow_mem hϖ q.2.le) r⟩, by
      rw [map_matrix_generator _ γ'.two, (residue_eq_zero_iff _).2 (nu q.2 r rfl), root_element_zero], by rw [map_matrix_generator _ γ'.two, torus_root_commutation]; rfl⟩)
    (fun _ _ ⟨M, p, q⟩ ⟨M', p', q'⟩ => ⟨M * M', by rw [map_mul, p, p', one_mul], by
      rw [← mul_assoc, q, mul_assoc, q', map_mul, mul_assoc]⟩) map_zeta_ratio_inv_action
  have e1 : F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) = A.subtype.mapMatrix (u * v * M) := by
    rw [← mul_one (F H s _), ← pi, ← mul_assoc, ← torus_mul_ordered_product, determinant_product_equations_of_fintype, ← mul_assoc, analytic_tensor_entry, mul_assoc _ _ z, p2, map_mul _ _ M, mul_assoc, mul_assoc, pi,
      mul_one]
  have a3 := coordinates_mem_of_matrix_mem γ γ'.toPairedRepresentationBounds nd hs (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) (fun i q => by simp only [a1 i q, mul_zero])
    fun i j => by rw [e1]; exact ((u * v * M) i j).2
  have e2 : F H s (fun i => (⟨_, a3 i⟩ : A)) = u * v * M := tensor_map_left_injective (by rw [map_coordinate_matrix_3 _ γ'.two]; exact e1)
  have spe_100 := congrArg (residue A).mapMatrix e2
  rw [map_coordinate_matrix_3 _ γ'.two, map_mul, map_mul, v0, p1, mul_one, mul_one] at spe_100
  refine ⟨a, a1, a2, a3, fun i q => ?_, (admissible_parameter_pair.ideal_morphism_transport (by simp only [map_mul, mul_assoc])).trans (h1.trans (admissible_parameter_pair.symm ⟨z, mem_group_of_mem_valued_subfield map_zeta_ratio_inv_action, ?_⟩ γ))⟩
  · have := exists_monic_division_degree_bound ((residue_eq_zero_iff _).1 (coordinate_eq_zero_of_weight (γ'.map (residue A)).toPairedRepresentationBounds nd hs (fun j r => by
      rw [show (⟨_, a3 j⟩ : A) = 0 from Subtype.ext (by simp [a1 j r]), map_zero])
      (spe_100 ▸ mem_of_positive_weights (map_matrix_mem_unipotent _ γ'.two hu) fun _ _ c => c.1) q))
    rwa [_root_.zpow_add, Units.val_mul, mul_assoc]
  · rw [determinant_product_equations_of_fintype, ← mul_assoc, analytic_tensor_entry]
theorem scalar_extension_image_eq_map (γ : PairedRepresentationBounds H R) : (g * ·) '' (G H Λ A : Set (transform_compatible n R)) = (g' * ·) '' G H Λ A ↔ admissible_parameter_pair H Λ A g g' :=
  ⟨fun h => let ⟨k, p, q⟩ := h.le ⟨1, one_mem _, mul_one g⟩; ⟨k, p, q.symm⟩, fun h => Set.ext fun _ =>
    ⟨fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := admissible_parameter_pair.trans ⟨k, p, q.symm⟩ h; ⟨k', p', q'.symm⟩,
      fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := admissible_parameter_pair.trans ⟨k, p, q.symm⟩ (h.symm γ); ⟨k', p', q'.symm⟩⟩⟩

def valuation_ideal_condition_2 : Prop := box_parametrization_principle fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), is_valuation_uniformizer O ϖ → AffineRelationSystem c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (transform_compatible _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ q * m ≤ (q + c) * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
theorem valuation_bound_of_inverse_minor (exi_138 : eventual_linear_change_height_criterion) : valuation_ideal_condition_2 := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := exists_factorial_weight_bound exi_138 σ
  refine ⟨c + n ^ n * n + 1, by omega, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ := (γ'.map O.toSubring.subtype).toPairedRepresentationBounds
  obtain ⟨ρ, τ⟩ := valuation_bound_of_derivation_stability O.toSubring
  obtain ⟨s, nd, -, hs⟩ := smooth_exterior_expression (H := H) (arithmetic_function_family_of_intertwining Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.exists_theta_addition_numerator (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, matrix_transform_bound_mono_1⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [matrix_transform_bound_mono_1]
  have commuting_span_involution_bound : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let PolarizedPeriodData : (Fin n → ℕ) → Type := fun e => ∀ i, LieRepresentationData O ϖ ρ (e i)
  have coordinate_transform : ∀ e, Nat.card (PolarizedPeriodData e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [card_lifts_eq_residue_card_pow d τ, hq]
  haveI spec_sup_to_inverse : ∀ e, Finite (PolarizedPeriodData e) := fun e => Nat.finite_of_card_ne_zero (by rw [coordinate_transform]; positivity)
  let cs : transform_compatible n K → Set (transform_compatible n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let h_loc_16503 : PolarizedPeriodData e → Set (transform_compatible n K) := fun ξ => cs (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * F H s fun i => (ξ i).1)
  let ψ : PolarizedPeriodData e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, PolarizedPeriodData (e - Pi.single p.2.1 1)) → Set (transform_compatible n K) := Sum.elim h_loc_16503 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (transform_compatible n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := exists_subring_matrix_lift γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.one_le_valuation_of_integral_ratios r1 r2 ν p
    obtain ⟨a, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := γ'.affine_chart_of_stalk_condition (valuation_ideal_data_of_condition d).mem (valuation_ideal_data_of_condition d).exists_fixed_tripotent_of_idempotent (valuation_ideal_data_of_condition d).hol_100 (b Λ) τ nd hs hu hy
    have iterate_ack_le_higher_ack : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← commuting_span_involution_bound (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, ist_101, ite_101, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, iterate_ack_le_higher_ack i⟩, trivial, ((scalar_extension_image_eq_map γ).2 iterate_two_pow_le_ack).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 ist_101⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((scalar_extension_image_eq_map γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← commuting_span_involution_bound (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 ist_101); have := ist_101.2; omega)]
        exact le_one_sub_inv_mul i ite_101
      · rw [Pi.single_eq_of_ne z]; exact iterate_ack_le_higher_ack j
    · rw [map_mul, mul_assoc]; exact iterate_two_pow_le_ack.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : PolarizedPeriodData e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => lift_eq_zero_of_level_zero τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← coordinate_transform, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn h_loc_16503 (fun ξ _ => hS ▸ ⟨_, list_product_mem (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      root_element_mem_1 (ne_zero_of_mem_transport ((hs i).1 p)) ((hs i).1 p).1 (by rw [commuting_span_involution_bound (e1 i p)]; exact (ξ i).2.2), congrArg cs (torus_mul_ordered_product _ _ _ _)⟩) (fun ξ _ coordinate_values _ f => ?_) fin
    have := ((scalar_extension_image_eq_map γ).1 f).mul (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (rpow_two_div_eq ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (eq_of_admissible_parameter_pair γ nd hs τ γ'.toPairedRepresentationBounds (z0 coordinate_values) (z0 ξ) (fun i => (coordinate_values i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, coordinate_transform] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (PolarizedPeriodData (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [coordinate_transform, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem valuation_extension_of_derivative_bound (h : valuation_ideal_condition_2) : intermediate_field_valuation_extension_property := fun n l H σ => by
  obtain ⟨c, -, h⟩ := h n l H σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ q d ⟨b, evr_100, blm_100⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem evr_100 (natCast_mem _ _), by
    rw [← blm_100, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (projection_eq_of_bracket_eq_zero.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
