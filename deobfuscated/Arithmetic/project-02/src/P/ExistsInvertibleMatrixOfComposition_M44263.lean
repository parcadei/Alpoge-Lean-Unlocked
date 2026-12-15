import P.LocalIntegralityBound_M78522
import P.UniformEndpointHypotheses_M64048

noncomputable section
namespace w_arith.UniformTestBounds.LocalFieldExtension_1
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L] {m : ℕ}
  {Q : Fin m → PadicComplexValuation K L} {R : Subring K} {c : AnalyticLocalSection K L m}

omit [IsAlgClosed K] [CharZero K] [Mie_100 K L] in
theorem ring_le_of_generators_mem {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hφ : c.φ ∈ S) (hz : c.z ∈ S)
    (hh : (c.val c.h)⁻¹ ∈ S) : c.ring R ≤ S := gen_mono_of_span_le.2 ⟨hc, by rintro _ (rfl | rfl | rfl) <;> assumption⟩

omit [IsAlgClosed K] [CharZero K] [Mie_100 K L] in
theorem mem_valuation_ring_of_mem_generated : c.φ ∈ c.ring R ∧ c.z ∈ c.ring R ∧ (c.val c.h)⁻¹ ∈ c.ring R :=
  ⟨coordinate_mem_generated_field (by simp), coordinate_mem_generated_field (by simp), coordinate_mem_generated_field (by simp)⟩

theorem exists_polynomial_clearing_denominators_1 (h : valuation_base_change_condition_1) (g : c.Num_100 R Q) {y : L} (hy : y ∈ c.ring R) :
    ∃ (n : ℕ) (p : K[X][Y]), (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = c.val c.h ^ n * y := by
  obtain ⟨-, -, h₁, h₂, -⟩ := h K L m Q R c g
  obtain ⟨n, hn⟩ := (h₂ y).1 hy
  obtain ⟨p, -, hp⟩ := (h₁ _).1 hn
  exact ⟨n, p, hp⟩

omit [CharZero K] in
theorem coprime_curve_degree_criterion (A : Subring L) (hc : ∀ a, algebraMap K L a ∈ A) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : PadicComplexValuation K L, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : L) < 1 :=
  exists_valuation_centered_at_ideal ⟨A.toSubsemiring, hc⟩ I h0 h1

theorem fiberwise_prime_presentation_of_window (h : UniformEndpointHypotheses) (g : c.Num_100 ⊤ Q) (le : preserves_product_and_polynomial_of_approx (⊤ : Subring K) c.φ ≤ c.ring ⊤) :
    c.FiberwisePrimePresentation ⊤ := by
  by_contra n
  have hc : ∀ a, algebraMap K L a ∈ c.ring ⊤ := fun a => algebra_map_mem_gen_1 trivial
  have mem : ∀ p, c.val p ∈ c.ring ⊤ := fun p =>
    aeval_aeval_mem_subring (R := ⊤) (fun a _ => hc a) mem_valuation_ring_of_mem_generated.1 mem_valuation_ring_of_mem_generated.2.1 fun _ _ => trivial
  obtain ⟨h₁, h₂, -⟩ := h.coordinate_fiber K L m Q ⊤ c g
  obtain ⟨P, hP, hI⟩ := coprime_curve_degree_criterion (c.ring ⊤) hc (Ideal.span {⟨_, mem (deriv_coordinate_ratio c.G)⟩, ⟨_, mem (derivative c.G)⟩})
    (fun e => h₂ (congrArg Subtype.val (Ideal.span_eq_bot.1 e ⟨_, mem (derivative c.G)⟩ (by simp)))) fun e => by
      obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 e)
      exact n ⟨a, a.2, b, b.2, congrArg Subtype.val e⟩
  have hφ := hP _ mem_valuation_ring_of_mem_generated.1
  refine padic_integral_polynomial_representation P hφ (hP _ mem_valuation_ring_of_mem_generated.2.1) g.tr h₁ (fun y hy => ?_)
    (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp))) (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp)))
  obtain ⟨w, e, hw⟩ := exists_local_integral_of_valuation_mem g.tr P hφ hy
  have cl := (h.closure K L ⊤ (fun _ => trivial) c.φ g.tr).2.2.2.1
  obtain ⟨n, q, -, hq⟩ := exists_polynomial_clearing_denominators_1 h.coordinate_fiber g (le ((cl w).2 fun P l => (hw P l).1))
  obtain ⟨n', p, -, hp⟩ := exists_polynomial_clearing_denominators_1 h.coordinate_fiber g (le ((cl _).2 fun P l => (hw P l).2))
  have u : P.1 (c.val c.h) = 1 := le_antisymm (hP _ (mem _)) (by
    have := hP _ mem_valuation_ring_of_mem_generated.2.2
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at this)
  unfold AnalyticLocalSection.val at *
  exact ⟨c.h ^ n * p, c.h ^ n' * q, by simp only [map_mul, map_pow, hq, u, e, one_pow, mul_one],
    by simp only [map_mul, map_pow, hq, hp]; ring⟩

variable {W : ValuationSubring K} (V : ValuationExtensionWithFrame L W)

omit [IsAlgClosed K] [CharZero K] [Mie_100 K L] in
def subring_residue_map {S : Subring L} (h : S ≤ V.V.toSubring) : S →+* V.extended_coordinate_values :=
  (residue V.V).comp (S.subtype.codRestrict V.V fun a => h a.2)

omit [IsAlgClosed K] [CharZero K] [Mie_100 K L] in
theorem valuation_restriction_apply {S : Subring L} (h : S ≤ V.V.toSubring) (a : S) : subring_residue_map V h a = V.dist_le_of_rare_residue_error a :=
  (V.residue_map_eq_residue_of_mem (h a.2)).symm

theorem valuation_eq_one_iff_not_lt {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : x ∈ U) :
    U.valuation x = 1 ↔ ¬ U.valuation x < 1 := by rw [not_lt, ((U.valuation_le_one_iff x).2 h).ge_iff_eq]

theorem inv_mem_of_valuation_eq_one_3 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : U.valuation x = 1) : x⁻¹ ∈ U :=
  (U.valuation_le_one_iff _).1 (by simp [h])

theorem exists_invertible_matrix_of_composition (h : UniformEndpointHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hV : V ∈ exists_bounded_irreducible_cover W φ)
    (cs : Finset (AnalyticLocalSection K L m)) (hc : ∀ c ∈ cs, c.φ = φ ∧ c.Num_100 W.toSubring Q ∧ c.z ∈ preserves_product_and_polynomial_of_approx W.toSubring φ ∧
      preserves_product_and_polynomial_of_approx W.toSubring φ ≤ c.ring W.toSubring ∧ c.FiberwisePrimePresentation W.toSubring) (β : AnalyticLocalSection K L m → L)
    (hβ : ∀ c, β c ∈ preserves_product_and_polynomial_of_approx W.toSubring φ) (sum : ∑ c ∈ cs, β c * c.val c.h = 1) {y : V.extended_coordinate_values}
    (hy : y ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring (ResidueField W)) (V.dist_le_of_rare_residue_error φ)) : ∃ y' ∈ preserves_product_and_polynomial_of_approx W.toSubring φ, V.dist_le_of_rare_residue_error y' = y := by
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, tr⟩ := hb V
  have le : preserves_product_and_polynomial_of_approx W.toSubring φ ≤ V.V.toSubring := mem_of_section_frame (fun a ha => (V.above a).2 ha) hV.1
  set A := (subring_residue_map V le).range
  have image_mem_of_dual_frames : ∀ a, a ∈ A ↔ ∃ y' ∈ preserves_product_and_polynomial_of_approx W.toSubring φ, V.dist_le_of_rare_residue_error y' = a := fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, b.2, by rw [← e, valuation_restriction_apply]⟩, fun ⟨b, m, e⟩ => ⟨⟨b, m⟩, by rw [← e, valuation_restriction_apply]⟩⟩
  have valuation_algebra_map : ∀ {a}, a ∈ preserves_product_and_polynomial_of_approx W.toSubring φ → V.dist_le_of_rare_residue_error a ∈ A := fun m => (image_mem_of_dual_frames _).2 ⟨_, m, rfl⟩
  have coordinate_transform : ∀ a ∈ W.toSubring, algebraMap K L a ∈ preserves_product_and_polynomial_of_approx W.toSubring φ := fun a m => adjoin_member_satisfies_approximation (algebra_map_mem_gen_1 m)
  have h_mem_1110 : φ ∈ preserves_product_and_polynomial_of_approx W.toSubring φ := adjoin_member_satisfies_approximation (coordinate_mem_generated_field rfl)
  have isa_101 : ∀ a, algebraMap (ResidueField W) V.extended_coordinate_values a ∈ A := fun a => by
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact V.map_algebra_map_eq_algebra_map_residue a ▸ valuation_algebra_map (coordinate_transform a a.2)
  obtain ⟨y, hyV, rfl⟩ := V.exists_preimage_of_integral y
  obtain ⟨s, hs, s1, hsy⟩ := (h.closure K L W hW φ (tr φ hV).1).2.2.2.2.2.2.2.1 V hV y hyV
  have s0 := V.residue_ne_zero_iff_valuation_eq_one.2 s1
  rw [← image_mem_of_dual_frames]
  by_contra n
  let I : Ideal A :=
    { carrier := {a | a.1 * V.dist_le_of_rare_residue_error y ∈ A}
      add_mem' := fun a b => by simpa [add_mul] using add_mem a b
      zero_mem' := by simp
      smul_mem' := fun a b e => by simpa [mul_assoc] using mul_mem a.2 e }
  obtain ⟨P, hP, hI⟩ := coprime_curve_degree_criterion A isa_101 I (fun e => by
    have : (⟨_, valuation_algebra_map hs⟩ : A) ∈ I := show V.dist_le_of_rare_residue_error s * V.dist_le_of_rare_residue_error y ∈ A from V.reduce_prime_pow_mul (le hs) hyV ▸ valuation_algebra_map hsy
    rw [e] at this
    exact s0 (congrArg Subtype.val this)) fun e => n (by
      have : (1 : A).1 * V.dist_le_of_rare_residue_error y ∈ A := (Ideal.eq_top_iff_one _).1 e
      simpa using this)
  obtain ⟨norm_bound_operator_action, hU⟩ := hb' ⟨V, P⟩
  set U := PolynomialIdentityWitness.ring ⟨V, P⟩
  have h_loc_318 : preserves_product_and_polynomial_of_approx W.toSubring φ ≤ U.toSubring := fun a m => (hU a).2.1.2 ⟨le m, hP _ (valuation_algebra_map m)⟩
  have lt : ∀ a ∈ U, ∀ b, U.valuation b < 1 → U.valuation (a * b) < 1 := fun a m b l => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff a).2 m)).trans_lt l
  have one : ∀ a ∈ preserves_product_and_polynomial_of_approx W.toSubring φ, ¬ U.valuation a < 1 → P.1 (V.dist_le_of_rare_residue_error a) = 1 := fun a m l =>
    (hP _ (valuation_algebra_map m)).eq_of_not_lt fun e => l ((hU a).2.2.2 ⟨le m, e⟩)
  obtain ⟨c, m, hh⟩ : ∃ c ∈ cs, ¬ U.valuation (c.val c.h) < 1 := by
    by_contra! e
    have := U.valuation.map_sum_lt one_ne_zero fun c m => lt _ (h_loc_318 (hβ c)) _ (e c m)
    simp [sum] at this
  obtain ⟨rfl, g, projective_reduction_family, lc, a, ha, b, hb, cont_diff_at_smul_fderiv_apply⟩ := hc c m
  have hB : c.val c.h ∈ preserves_product_and_polynomial_of_approx W.toSubring c.φ := aeval_aeval_mem_subring coordinate_transform h_mem_1110 projective_reduction_family fun i j => (g.coeff i j).2
  have h_loc_11205 : c.ring W.toSubring ≤ U.toSubring := ring_le_of_generators_mem (fun a m => h_loc_318 (coordinate_transform a m)) (h_loc_318 h_mem_1110) (h_loc_318 projective_reduction_family)
    (inv_mem_of_valuation_eq_one_3 U ((valuation_eq_one_iff_not_lt U (h_loc_318 hB)).2 hh))
  obtain ⟨G, hG⟩ := lift_fst_eq_sum c.G fun i j => (g.coeff i j).1
  have is_analytic_over_of_involution_preserving := fun p => (residue_eval_relation V (le h_mem_1110) (le projective_reduction_family) p).2
  have quadratic_residual_le_two : ∀ p : W[X][Y], c.val (p.map (mapRingHom W.subtype)) ∈ preserves_product_and_polynomial_of_approx W.toSubring c.φ := fun p =>
    aeval_aeval_mem_subring coordinate_transform h_mem_1110 projective_reduction_family fun i j => by simp
  have t' := (mv _).1 hV
  have : V.dist_le_of_rare_residue_error (s * y) / V.dist_le_of_rare_residue_error s ∈ place_subalgebra_1 A P := by
    refine valuation_bound_of_algebraic_relation P A hP isa_101 (valuation_algebra_map h_mem_1110) (valuation_algebra_map projective_reduction_family) t' (G := G.map (mapRingHom (residue W))) ?_ ?_ ?_ (valuation_algebra_map hsy) (valuation_algebra_map hs) ?_
    · rw [← is_analytic_over_of_involution_preserving, hG]; exact (congrArg V.dist_le_of_rare_residue_error g.root).trans V.ad_mul_vec_eq_zero_map
    · rw [bivariate_derivation_identity, diagonal_derivation_map, derivative_map, ← is_analytic_over_of_involution_preserving, ← is_analytic_over_of_involution_preserving]
      rw [← hG, bivariate_derivation_identity, diagonal_derivation_map, derivative_map] at cont_diff_at_smul_fderiv_apply
      by_contra! e
      have := U.valuation.map_add_lt (lt a (h_loc_11205 ha) _ (not_not.1 (mt (one _ (quadratic_residual_le_two _)) e.1)))
        (lt b (h_loc_11205 hb) _ (not_not.1 (mt (one _ (quadratic_residual_le_two _)) e.2)))
      simp [cont_diff_at_smul_fderiv_apply] at this
    · intro a₀ m₀
      obtain ⟨a, m, rfl⟩ := (image_mem_of_dual_frames a₀).1 m₀
      obtain ⟨n, p, hp, e⟩ := exists_polynomial_clearing_denominators_1 h.coordinate_fiber g (lc m)
      obtain ⟨p, rfl⟩ := lift_fst_eq_sum p hp
      refine ⟨_, pow_mem (valuation_algebra_map hB) n, by rw [map_pow, one _ hB hh, one_pow], _, Eq.trans ?_ (is_analytic_over_of_involution_preserving p)⟩
      rw [← V.reduction_pow (le hB), ← V.reduce_prime_pow_mul (pow_mem (le hB) n) (le m), ← e]; rfl
    · rw [V.reduce_prime_pow_mul (le hs) hyV, mul_div_cancel_left₀ _ s0]
      exact ((h.closure _ _ ⊤ (fun _ => trivial) _ t').2.2.2.1 _).1 hy P (hP _ (valuation_algebra_map h_mem_1110))
  rw [V.reduce_prime_pow_mul (le hs) hyV, mul_div_cancel_left₀ _ s0] at this
  obtain ⟨t, ht, e, m⟩ := this
  exact (hI ⟨t, ht⟩ m).ne e

end w_arith.UniformTestBounds.LocalFieldExtension_1
