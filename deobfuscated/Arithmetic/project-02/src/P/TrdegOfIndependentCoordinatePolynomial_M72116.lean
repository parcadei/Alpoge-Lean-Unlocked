import P.AevalAevalMemSubring_M39909
import P.ExistsAnalyticInverseAdd_M67620

namespace w_arith.UniformTestBounds.IntegralValuedExtension
open has_bounded_polynomial_representation.V IsLocalRing Module Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → PadicComplexValuation K L}
  {d : Derivation K L L} {C : Isr_100 K L} {f η : L} {n : ℕ} {e : Fin n → L}

theorem ControlledMovingFrame.trdeg_of_independent_coordinate_polynomials (H : ControlledMovingFrame W Q d C f η) : Transcendental K f := H.inertia_action_of_finite_order.elim fun ν _ => ν.tr

theorem bounded_adjoin_representation_generator {R : Subring K} (e : Fin n → L) (i : Fin n) : bounded_adjoin_representation R e (e i) :=
  ⟨Pi.single i 1, fun j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by
    simp [Pi.single_apply]⟩

variable [IsAlgClosed K] [Mie_100 K L]

theorem ControlledMovingFrame.valuation_base_change_of_order_one (H : ControlledMovingFrame W Q d C f η) (y : L) :
    η * y ∈ galois_double_theta_translate (16 • (C + ∑ j, field_range_le_of_ratios_generate (Q j))) ↔ y ∈ galois_double_theta_translate (2 • (exists_monic_division_degree_bound K f)⁻) := by
  rcases eq_or_ne y 0 with rfl | frame_residual
  · simp
  · rw [mem_divisor_space_iff_1 frame_residual, mem_divisor_space_iff_1 (mul_ne_zero H.ne frame_residual), deriv_mul_eventually H.ne frame_residual, ← H.div, add_comm (exists_monic_division_degree_bound K η) (exists_monic_division_degree_bound K y), add_assoc]

theorem polarization_eq_sub {P : PadicComplexValuation K L} (hP : P.1 f ≤ 1) : (2 • (exists_monic_division_degree_bound K f)⁻) P = 0 := by
  have := (P.valuation_exponent_nonneg f).2 hP
  rw [← local_order_eq_valuation_exponent] at this
  simp [negPart_def, this]

theorem ControlledMovingFrame.tangent_minor_polynomial (H : ControlledMovingFrame W Q d C f η) : relative_derivation_pair_condition W d 16 (C + ∑ j, field_range_le_of_ratios_generate (Q j)) f η :=
  ⟨H.unit, fun P hP => by
    rw [eq_neg_iff_add_eq_zero, ← local_order_eq_valuation_exponent, ← Finsupp.add_apply, H.div, polarization_eq_sub hP]⟩

variable [CharZero K] (h : UniformGenerationHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem mem_of_cover_membership (tr : Transcendental K f) {x : L} (hx : x ∈ galois_double_theta_translate (2 • (exists_monic_division_degree_bound K f)⁻))
    (hV : ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f := by
  obtain ⟨-, -, -, a, b, -⟩ := h.closure K L W hW f tr
  refine (b x).2 ⟨(a x).2 fun P hP => ?_, hV⟩
  have := mem_divisor_space_iff.1 hx P
  rwa [polarization_eq_sub hP] at this

theorem ControlledMovingFrame.approximation_ring_eq (H : ControlledMovingFrame W Q d C f η) (hs : ∀ y, bounded_adjoin_representation W.toSubring e y ↔
    y ∈ galois_double_theta_translate (16 • (C + ∑ j, field_range_le_of_ratios_generate (Q j))) ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, y / η ∈ V.V) :
    gen W.toSubring (Set.range fun i => e i / η) = preserves_product_and_polynomial_of_approx W.toSubring f := by
  obtain ⟨ν, -, deg⟩ := H.inertia_action_of_finite_order
  refine le_antisymm (gen_mono_of_span_le.2 ⟨fun a ha => adjoin_member_satisfies_approximation _ _ (algebra_map_mem_gen_1 ha), ?_⟩)
    ((h.generate K L W hW f m Q ν deg).trans (gen_mono_of_span_le.2 ⟨fun a ha => algebra_map_mem_gen_1 ha, fun x hx => ?_⟩))
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, b⟩ := (hs _).1 (bounded_adjoin_representation_generator e i)
    exact mem_of_cover_membership h hW ν.tr ((H.valuation_base_change_of_order_one _).1 (by rwa [mul_div_cancel₀ _ H.ne])) b
  · obtain ⟨a, ha, c⟩ := (hs (η * x)).2 ⟨(H.valuation_base_change_of_order_one x).2 hx.1, by
      rw [mul_div_cancel_left₀ _ H.ne]; exact hx.2⟩
    have : x = ∑ i, algebraMap K L (a i) * (e i / η) := by
      rw [← mul_div_cancel_left₀ x H.ne, c, Finset.sum_div]
      simp only [Algebra.smul_def, mul_div_assoc]
    rw [this]
    exact sum_mem fun i _ => mul_mem (algebra_map_mem_gen_1 (ha i)) (coordinate_mem_generated_field ⟨i, rfl⟩)

theorem exists_invertible_matrix_of_composition (tr : Transcendental K f) {s : Set L} (hs : gen W.toSubring s = preserves_product_and_polynomial_of_approx W.toSubring f) :
    preserves_product_and_polynomial_of_approx (⊤ : Subring K) f ≤ gen (⊤ : Subring K) s := fun x hx => by
  obtain ⟨fin, -, -, -, b, -⟩ := h.closure K L W hW f tr
  have : ∀ V : ValuationExtensionWithFrame L W, ∃ a ∈ W, a ≠ 0 ∧ algebraMap K L a * x ∈ V.V := fun V => by
    by_cases c : x ∈ V.V
    · exact ⟨1, one_mem _, one_ne_zero, by simpa using c⟩
    obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 V).2.1 x
    have nonarchimedean_sum_le_one_mul : a ∉ W := by rwa [← V.above, ← V.V.valuation_le_one_iff, ← ha, V.V.valuation_le_one_iff]
    have a0 : a ≠ 0 := fun z => nonarchimedean_sum_le_one_mul (z ▸ zero_mem _)
    refine ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left nonarchimedean_sum_le_one_mul, inv_ne_zero a0, (V.V.valuation_le_one_iff _).1 ?_⟩
    rw [map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0]
    simp
  choose a scale_by_seven_fifths a0 ha using this
  have p0 : ∏ V ∈ fin.toFinset, a V ≠ 0 := Finset.prod_ne_zero_iff.2 fun V _ => a0 V
  have : algebraMap K L (∏ V ∈ fin.toFinset, a V) * x ∈ preserves_product_and_polynomial_of_approx W.toSubring f := by
    refine (b _).2 ⟨mul_mem (adjoin_member_satisfies_approximation _ _ (algebra_map_mem_gen_1 trivial)) hx, fun V hV => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (fin.mem_toFinset.2 hV), map_mul, mul_assoc]
    exact mul_mem ((V.above _).2 (prod_mem fun V _ => scale_by_seven_fifths V)) (ha V)
  have := mul_mem (algebra_map_mem_gen_1 (a := (∏ V ∈ fin.toFinset, a V)⁻¹) (Subring.mem_top _))
    (coordinate_condition_of_subfield_le le_top subset_rfl (hs.ge this))
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ p0, map_one, one_mul] at this

theorem ControlledMovingFrame.exists_ring_model_of_galois_rat_func (hd : d ≠ 0) (hC : frame_valuation_condition_1 d C) (H : ControlledMovingFrame W Q d C f η) : ∃ s : Finset (AnalyticLocalSection K L m),
    (∀ c ∈ s, c.φ = f ∧ c.point_coordinate_condition W ⊤ ∧ c.Num_100 W.toSubring Q ∧ subring_element_condition (c.ring W.toSubring) (η / c.log_abs_eq_neg_weight_mul_ord Q d ^ 16)) ∧
      ∃ β : AnalyticLocalSection K L m → L, (∀ c, β c ∈ preserves_product_and_polynomial_of_approx W.toSubring f) ∧ ∑ c ∈ s, β c * c.val c.h = 1 := by
  obtain ⟨ν, t, -⟩ := H.inertia_action_of_finite_order
  let S : Set (AnalyticLocalSection K L m) := {c | c.φ = f ∧ c.point_coordinate_condition W ⊤ ∧ c.Num_100 W.toSubring Q ∧
    subring_element_condition (c.ring W.toSubring) (η / c.log_abs_eq_neg_weight_mul_ord Q d ^ 16)}
  have const : ∀ a ∈ W, algebraMap K L a ∈ preserves_product_and_polynomial_of_approx W.toSubring f := fun a ha => adjoin_member_satisfies_approximation _ _ (algebra_map_mem_gen_1 ha)
  have mem : ∀ c ∈ S, c.val c.h ∈ preserves_product_and_polynomial_of_approx W.toSubring f := by
    rintro c ⟨rfl, c₁, c₂, -⟩
    exact aeval_aeval_mem_subring c (adjoin_member_satisfies_approximation _ _ (coordinate_mem_generated_field rfl)) c₁.1 fun i j => const _ (c₂.coeff i j).2
  let v : AnalyticLocalSection K L m → preserves_product_and_polynomial_of_approx W.toSubring f := fun c => if hc : c ∈ S then ⟨_, mem c hc⟩ else 0
  have wed_100 : ∀ c ∈ S, (v c : L) = c.val c.h := fun c hc => by simp only [v, dite_eq_left hc]
  have top : Ideal.span (v '' S) = ⊤ := by
    by_contra ne
    obtain ⟨U₀, le, hU₀⟩ := Ideal.image_subset_nonunits_valuationSubring _ ne
    obtain ⟨U, norm_bound_operator_action, hU⟩ := exists_refining_valuation_subring (W := W) U₀ fun a ha => le (const a ha)
    have lt : ∀ c ∈ S, U.valuation (c.val c.h) < 1 := fun c hc =>
      hU _ (U₀.mem_nonunits_iff.1 (hU₀ ⟨v c, Ideal.subset_span ⟨c, hc, rfl⟩, wed_100 c hc⟩))
    obtain ⟨c, p, c₁, hp, c₂, c₃⟩ := h.nonproportional_of_distinct_unit_residues K L W hW f m Q ν t d C hd hC 16 η H.tangent_minor_polynomial
    have := lt c ⟨c₁, c₃⟩
    rw [c₂, AnalyticLocalSection.val, aevalAeval_C, c₁] at this
    obtain ⟨a, scale_by_seven_fifths, ha⟩ := local_implicit_function_estimate (W := W) U hp (fun i => by simpa [c₂] using (c₃.2.1.coeff 0 i).2) this
    obtain ⟨c, c₁, c₂, c₃⟩ := (h.exists_curve_derivation_bound K L W hW f m Q ν t d C hd hC).2.2 16 η H.tangent_minor_polynomial U norm_bound_operator_action
      (fun c => ha.not_ge (c.2 a)) (by
        simpa using add_mem ((U.valuation_le_one_iff _).1 ha.le) ((norm_bound_operator_action a).2 scale_by_seven_fifths))
    have hc : c ∈ S := ⟨c₁, ⟨c₂.1, c₂.2.1, fun _ _ => trivial⟩, c₃⟩
    exact (lt c hc).ne (valuation_of_nonzero_constant_coeff c₃.1.ne ((U.valuation_le_one_iff _).1 (lt c hc).le)
      (c₂.2.2 (coordinate_mem_generated_field (by simp))))
  obtain ⟨s, hs, β, hβ⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 ((Ideal.eq_top_iff_one _).1 top)
  refine ⟨s, fun c hc => hs hc, fun c => if hc : c ∈ s then β ⟨c, hc⟩ else 0, fun c => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [Subtype.prop _, zero_mem _]
  · have := congrArg (Subring.subtype _) hβ
    rw [map_sum, map_one] at this
    rw [← this, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => by simp [wed_100 c (hs c.2)]

theorem exists_dual_coordinate_expansion (tr : Transcendental K f) (he : ∀ i, e i ∈ preserves_product_and_polynomial_of_approx W.toSubring f)
    (hi : LinearIndependent (ResidueField W) fun i (V : exists_bounded_irreducible_cover W f) => V.1.dist_le_of_rare_residue_error (e i)) :
    ∃ (γ : Fin n → L) (p : Fin n → Fin n → K[X]) (i : Fin n → ℕ), (∀ a, γ a ∈ preserves_product_and_polynomial_of_approx W.toSubring f) ∧
    (∀ a a', polynomial_valuation_condition_at_pair f (e a * γ a') (p a a')) ∧
      subring_element_condition W.toSubring (Matrix.of fun a a' => (p a a').coeff (i a')).det := by
  obtain ⟨-, -, -, -, b, T, -⟩ := h.closure K L W hW f tr
  choose p hp ad_mul_vec_decomposition using fun (a : Fin n) (γ : preserves_product_and_polynomial_of_approx W.toSubring f) => T _ (mul_mem (he a) γ.2)
  let w : preserves_product_and_polynomial_of_approx W.toSubring f × ℕ → Fin n → W := fun x a => ⟨(p a x.1).coeff x.2, ad_mul_vec_decomposition _ _ _⟩
  obtain ⟨σ, hσ⟩ := exists_automorphisms_det_ne_zero (fun x a => residue W (w x a)) fun c hc => by
    choose c' hc' using fun a => residue_surjective (c a)
    have small := (h.frame K L W hW f tr).2.1 (∑ a, algebraMap K L (c' a) * e a)
      (sum_mem fun a _ => mul_mem (adjoin_member_satisfies_approximation _ _ (algebra_map_mem_gen_1 (c' a).2)) (he a)) fun β hβ q i hq => by
        have : q = ∑ a, (c' a : K) • p a ⟨β, hβ⟩ := by
          refine transcendental_iff_injective.1 tr ?_
          rw [← hq, map_sum, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, ← hp, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower]
          rfl
        have z := hc (⟨β, hβ⟩, i)
        simp only [← hc', ← map_mul, ← map_sum] at z
        rw [residue_eq_zero_iff, W.valuation_lt_one_iff] at z
        simpa [this, w] using z
    refine funext (Fintype.linearIndependent_iff.1 hi c (funext fun V => ?_))
    have polynomial_eval_at_point := fun a => ((b _).1 (he a)).2 V.1 V.2
    have := (V.1.valuation_bound_of_cusp_coeffs ((V.1.V.valuation_le_one_iff _).1 (small V.1 V.2).le)).2 (small V.1 V.2)
    have e' : ∑ a, algebraMap K L (c' a) * e a = (∑ a, V.1.exists_adjoin_lift (c' a) * ⟨e a, polynomial_eval_at_point a⟩ : V.1.V) := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [e', V.1.dist_le_of_rare_residue_error_eq_residue, map_sum] at this
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans this
    rw [Pi.smul_apply, Algebra.smul_def, map_mul, ← hc', V.1.residue_map_eq_residue_of_mem (polynomial_eval_at_point a)]
    rfl
  refine ⟨fun a => (σ a).1, fun a a' => p a (σ a').1, fun a => (σ a).2, fun a => (σ a).1.2, fun a a' => hp _ _, ?_⟩
  let M : Matrix (Fin n) (Fin n) W := .of fun a a' => w (σ a') a
  have u : IsUnit M.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]; exact hσ
  have e' : (Matrix.of fun a a' => (p a (σ a').1).coeff (σ a').2).det = (M.det : K) := (W.subtype.map_det M).symm
  have v := (W.valuation_eq_one_iff _).1 u
  rw [e']
  exact ⟨fun z => by simp [z] at v, M.det.2, (W.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])⟩

end w_arith.UniformTestBounds.IntegralValuedExtension
