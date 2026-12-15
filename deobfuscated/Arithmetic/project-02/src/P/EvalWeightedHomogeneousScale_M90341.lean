import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace intermediate_field_of_polynomial

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem eval_weighted_homogeneous_scale {N : ℕ} {S : Type} [CommRing S] [Algebra L S] {G : MvPolynomial (Fin N) L} {e : ℕ}
    (hG : G.IsHomogeneous e) (c : S) (v : Fin N → S) :
    aeval (fun i => c * v i) G = c ^ e * aeval v G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hG (mem_support_iff.mp hd)
    rw [← this]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem sub_eval_mem_span_coordinate_differences {N : ℕ} (g : Fin N → L) (P : MvPolynomial (Fin N) L) :
    P - C (aeval g P) ∈
      Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L)) := by
  set I := Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L))
  rw [← Ideal.Quotient.eq]
  have h : Ideal.Quotient.mkₐ L I =
      (Ideal.Quotient.mkₐ L I).comp ((Algebra.ofId L _).comp (aeval g)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, aeval_X, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      MvPolynomial.algebraMap_eq]
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  have := DFunLike.congr_fun h P
  simpa [MvPolynomial.algebraMap_eq] using this

def chart_eval_hom (V : ProjectiveImageCriterion L K) (b : Fin (V.M + 1)) : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] V.exists_chart_for_parameter_fiber b :=
  aeval fun a => ⟨V.x a / V.x b, coordinate_ratio_mem_field V b a⟩

theorem chart_eval_hom_apply (V : ProjectiveImageCriterion L K) (b : Fin (V.M + 1)) (P : MvPolynomial (Fin (V.M + 1)) L) :
    (chart_eval_hom V b P : K) = aeval (fun a => V.x a / V.x b) P := by
  rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, chart_eval_hom, comp_aeval]
  rfl

theorem chart_eval_surjective_1 (V : ProjectiveImageCriterion L K) (b : Fin (V.M + 1)) (c : V.exists_chart_for_parameter_fiber b) : ∃ P, chart_eval_hom V b P = c := by
  have h := c.2
  change (c : K) ∈ Algebra.adjoin L (Set.range fun i => V.x i / V.x b) at h
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, hP⟩ := h
  exact ⟨P, Subtype.ext (by rw [chart_eval_hom_apply]; exact hP)⟩

section ev

variable {V : ProjectiveImageCriterion L K} {b : Fin (V.M + 1)} {y : Fin (V.M + 1) → L}
  (hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
    aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0)

variable (y) in
def fiber_chart_value (c : V.exists_chart_for_parameter_fiber b) : L := aeval (fun a => y a / y b) (chart_eval_surjective_1 V b c).choose

include hcp in
theorem eval_chart_eq_aeval_div (P : MvPolynomial (Fin (V.M + 1)) L) :
    fiber_chart_value y (chart_eval_hom V b P) = aeval (fun a => y a / y b) P := by
  have hQ := (chart_eval_surjective_1 V b (chart_eval_hom V b P)).choose_spec
  have h := hcp ((chart_eval_surjective_1 V b (chart_eval_hom V b P)).choose - P) (by
    rw [map_sub, ← chart_eval_hom_apply, ← chart_eval_hom_apply, hQ, sub_self])
  rw [map_sub, sub_eq_zero] at h
  exact h

def bind_constants_eq_eval : V.exists_chart_for_parameter_fiber b →ₐ[L] L where
  toFun := fiber_chart_value y
  map_one' := by rw [← map_one (chart_eval_hom V b), eval_chart_eq_aeval_div hcp, map_one]
  map_mul' c d := by
    obtain ⟨P, rfl⟩ := chart_eval_surjective_1 V b c
    obtain ⟨Q, rfl⟩ := chart_eval_surjective_1 V b d
    rw [← map_mul, eval_chart_eq_aeval_div hcp, eval_chart_eq_aeval_div hcp, eval_chart_eq_aeval_div hcp, map_mul]
  map_zero' := by rw [← map_zero (chart_eval_hom V b), eval_chart_eq_aeval_div hcp, map_zero]
  map_add' c d := by
    obtain ⟨P, rfl⟩ := chart_eval_surjective_1 V b c
    obtain ⟨Q, rfl⟩ := chart_eval_surjective_1 V b d
    rw [← map_add, eval_chart_eq_aeval_div hcp, eval_chart_eq_aeval_div hcp, eval_chart_eq_aeval_div hcp, map_add]
  commutes' r := by
    rw [← AlgHom.commutes (chart_eval_hom V b) r, eval_chart_eq_aeval_div hcp, AlgHom.commutes]

theorem chart_substitution_eq_eval_ratios (P : MvPolynomial (Fin (V.M + 1)) L) :
    bind_constants_eq_eval hcp (chart_eval_hom V b P) = aeval (fun a => y a / y b) P :=
  eval_chart_eq_aeval_div hcp P

def eventually_bounded_family_relation_of_mem_adjoin : PrimeSpectrum (V.exists_chart_for_parameter_fiber b) := ⟨RingHom.ker (bind_constants_eq_eval hcp), RingHom.ker_isPrime _⟩

theorem mem_ideal_iff_eval_eq_zero (c : V.exists_chart_for_parameter_fiber b) : c ∈ (eventually_bounded_family_relation_of_mem_adjoin hcp).asIdeal ↔ bind_constants_eq_eval hcp c = 0 := RingHom.mem_ker

end ev

section loc

variable {V : ProjectiveImageCriterion L K} {b : Fin (V.M + 1)} (q : PrimeSpectrum (V.exists_chart_for_parameter_fiber b))

theorem indicator_transform_mono : V.exists_chart_for_parameter_fiber b ≤ exists_column_choice_for_det_product q := fun _ h => mem_local_ring_of_mem_ring q h

def chart_fiber_algebra : Algebra (V.exists_chart_for_parameter_fiber b) (exists_column_choice_for_det_product q) := (Subalgebra.inclusion (indicator_transform_mono q)).toRingHom.toAlgebra

attribute [local instance] chart_fiber_algebra

theorem tower_1 : IsScalarTower L (V.exists_chart_for_parameter_fiber b) (exists_column_choice_for_det_product q) := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem is_localization_prime_complement : IsLocalization q.asIdeal.primeCompl (exists_column_choice_for_det_product q) := by
  refine (isLocalization_iff _ _).2 ⟨fun s => ?_, fun r => ?_, fun {a c} h => ?_⟩
  · exact isUnit_iff_exists_inv.2 ⟨⟨((s : V.exists_chart_for_parameter_fiber b) : K)⁻¹, inv_mem_local_ring s.2⟩,
      Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_not_mem_prime_2 s.2))⟩
  · obtain ⟨s, hs, h⟩ := mem_of_uniform_section_bounds.1 r.2
    exact ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext (by
      change (r : K) * (s : K) = (s : K) * r
      ring)⟩
  · have h0 := congrArg (fun r : exists_column_choice_for_det_product q => (r : K)) h
    have h' : a = c := Subtype.ext h0
    exact ⟨1, by rw [h']⟩

end loc

attribute [local instance] chart_fiber_algebra

theorem prime_specialization_of_uniformizer (h_loc_21030 : affine_ratio_cover_point_coordinates) (h_loc_4848 : fraction_field_place_extending_evaluation) (h_le_822 : polynomial_chart_coordinate_space) : number_field_generation_condition_4 := by
  intro L K _ _ _ _ V n y hn hy hs
  obtain ⟨b, σ, hyb, hrel⟩ := hs
  have hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
      aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0 :=
    fun P => h_le_822 L K V y b P hy hyb
  set f : Fin (V.M + 1) → K := fun a => V.x a / V.x b with hf
  set g : Fin (V.M + 1) → L := fun a => y a / y b with hg
  set q := eventually_bounded_family_relation_of_mem_adjoin hcp with hq
  have := is_localization_prime_complement q
  have := tower_1 q
  have hU : ∀ s : q.asIdeal.primeCompl, IsUnit (bind_constants_eq_eval hcp (s : V.exists_chart_for_parameter_fiber b)) := fun s =>
    isUnit_iff_ne_zero.2 fun h => s.2 ((mem_ideal_iff_eval_eq_zero hcp _).2 h)
  let generated_degree_bound_of_free_polydisc : exists_column_choice_for_det_product q →ₐ[L] L := IsLocalization.liftAlgHom (M := q.asIdeal.primeCompl) hU
  have h_loc_16249 : ∀ c, generated_degree_bound_of_free_polydisc (algebraMap (V.exists_chart_for_parameter_fiber b) (exists_column_choice_for_det_product q) c) = bind_constants_eq_eval hcp c := fun c =>
    IsLocalization.lift_eq hU c
  have hmul : ∀ (r : exists_column_choice_for_det_product q) (s c : V.exists_chart_for_parameter_fiber b), (s : K) * r = c → generated_degree_bound_of_free_polydisc r * bind_constants_eq_eval hcp s = bind_constants_eq_eval hcp c := by
    intro r s c h
    have h' : r * algebraMap _ (exists_column_choice_for_det_product q) s = algebraMap _ _ c :=
      Subtype.ext (by change (r : K) * s = c; rw [mul_comm, h])
    rw [← h_loc_16249, ← h_loc_16249, ← map_mul, h']
  let h_loc_24101 : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] exists_column_choice_for_det_product q :=
    (IsScalarTower.toAlgHom L (V.exists_chart_for_parameter_fiber b) (exists_column_choice_for_det_product q)).comp (chart_eval_hom V b)
  have h_loc_1022 : ∀ P, (h_loc_24101 P : K) = aeval f P := fun P => chart_eval_hom_apply V b P
  have h_loc_23670 : ∀ P, generated_degree_bound_of_free_polydisc (h_loc_24101 P) = aeval g P := fun P => (h_loc_16249 _).trans (chart_substitution_eq_eval_ratios hcp P)
  have hunit : ∀ r : exists_column_choice_for_det_product q, generated_degree_bound_of_free_polydisc r ≠ 0 → IsUnit r := by
    intro r h
    obtain ⟨s, hs, hsr⟩ := mem_of_uniform_section_bounds.1 r.2
    have hs' : bind_constants_eq_eval hcp s ≠ 0 := fun h' => hs ((mem_ideal_iff_eval_eq_zero hcp _).2 h')
    have hc : bind_constants_eq_eval hcp ⟨_, hsr⟩ ≠ 0 := by rw [← hmul r s ⟨_, hsr⟩ rfl]; exact mul_ne_zero h hs'
    have h_loc_4405 : (⟨_, hsr⟩ : V.exists_chart_for_parameter_fiber b) ∉ q.asIdeal := fun h' => hc ((mem_ideal_iff_eval_eq_zero hcp _).1 h')
    have hr0 : (r : K) ≠ 0 := fun h' => coe_ne_zero_of_not_mem_prime_2 h_loc_4405 (by simp [h'])
    refine isUnit_iff_exists_inv.2 ⟨⟨(r : K)⁻¹, mem_of_uniform_section_bounds.2 ⟨⟨_, hsr⟩, h_loc_4405, ?_⟩⟩,
      Subtype.ext (mul_inv_cancel₀ hr0)⟩
    change (s : K) * r * (r : K)⁻¹ ∈ V.exists_chart_for_parameter_fiber b
    rw [mul_inv_cancel_right₀ hr0]
    exact s.2
  let t : Fin n → exists_column_choice_for_det_product q := fun j => h_loc_24101 (X (σ j) - C (g (σ j)))
  let z : Fin n → K := fun j => (t j : K)
  have h_le_2623 : ∀ r : exists_column_choice_for_det_product q, generated_degree_bound_of_free_polydisc r = 0 ↔ r ∈ Ideal.span (Set.range t) := by
    intro r
    constructor
    · intro h0
      obtain ⟨s, hs, hsr⟩ := mem_of_uniform_section_bounds.1 r.2
      obtain ⟨P, hP⟩ := chart_eval_surjective_1 V b ⟨_, hsr⟩
      have hPz : aeval g P = 0 := by
        have h1 := hmul r s ⟨_, hsr⟩ rfl
        rw [h0, zero_mul, ← hP, chart_substitution_eq_eval_ratios] at h1
        exact h1.symm
      have h_loc_3566 := sub_eval_mem_span_coordinate_differences g P
      rw [hPz, map_zero, sub_zero] at h_loc_3566
      have h1 : h_loc_24101 P ∈ Ideal.span (Set.range t) := by
        have h2 := Ideal.mem_map_of_mem h_loc_24101 h_loc_3566
        rw [Ideal.map_span] at h2
        refine (Ideal.span_le.2 ?_) h2
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        obtain ⟨lower_block_projection_1, h_loc_4849, hsP, h_loc_22248⟩ := hrel i
        have hQ : h_loc_24101 (lower_block_projection_1 * (X i - C (y i / y b)) - ∑ j, h_loc_4849 j * (X (σ j) - C (y (σ j) / y b)))
            = 0 := Subtype.ext (by rw [h_loc_1022]; exact h_loc_22248)
        rw [map_sub, map_mul, map_sum, sub_eq_zero] at hQ
        simp only [map_mul] at hQ
        obtain ⟨w, hw⟩ := (hunit (h_loc_24101 lower_block_projection_1) (by rw [h_loc_23670]; exact hsP)).exists_left_inv
        have h3 : h_loc_24101 (X i - C (g i)) = w * ∑ j, h_loc_24101 (h_loc_4849 j) * t j := by
          rw [← hQ, ← mul_assoc, hw, one_mul]
        rw [SetLike.mem_coe, h3]
        exact Ideal.mul_mem_left _ _
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
      have h2 : r * algebraMap _ (exists_column_choice_for_det_product q) s = h_loc_24101 P := Subtype.ext (by
        rw [h_loc_1022, ← chart_eval_hom_apply, hP]
        change (r : K) * s = s * r
        ring)
      obtain ⟨w, hw⟩ := (IsLocalization.map_units (exists_column_choice_for_det_product q)
        (⟨s, hs⟩ : q.asIdeal.primeCompl)).exists_right_inv
      have h3 : r = h_loc_24101 P * w := by rw [← h2, mul_assoc, hw, mul_one]
      rw [h3]
      exact Ideal.mul_mem_right _ _ h1
    · intro h
      have hle : Ideal.span (Set.range t) ≤ RingHom.ker generated_degree_bound_of_free_polydisc := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        simp [t, h_loc_23670]
      exact hle h
  have house_zero_2 : ∀ r : exists_column_choice_for_det_product q, (r : K) ∈ affine_ratio_relations V b q ↔ generated_degree_bound_of_free_polydisc r = 0 := by
    intro r
    constructor
    · rintro ⟨s, a, hs, ha, h⟩
      have h1 := hmul r s a h
      rw [(mem_ideal_iff_eval_eq_zero hcp a).1 ha] at h1
      exact (mul_eq_zero.1 h1).resolve_right fun h' => hs ((mem_ideal_iff_eval_eq_zero hcp _).2 h')
    · intro h0
      obtain ⟨s, hs, hsr⟩ := mem_of_uniform_section_bounds.1 r.2
      refine ⟨s, ⟨_, hsr⟩, hs, (mem_ideal_iff_eval_eq_zero hcp _).2 ?_, rfl⟩
      rw [← hmul r s ⟨_, hsr⟩ rfl, h0, zero_mul]
  have hlo_136 : is_unit_of_specialized_block_matrix (V.localRing_1 b q) z = affine_ratio_relations V b q := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      let cr : Fin n → exists_column_choice_for_det_product q := fun i => ⟨c i, mem_of_uniform_section_bounds.2 (hc i)⟩
      have h1 : (∑ i, c i * z i) = ((∑ i, cr i * t i : exists_column_choice_for_det_product q) : K) := by
        simp [cr, z]
      rw [h1, house_zero_2]
      exact (h_le_2623 _).2 (Ideal.mem_span_range_iff_exists_fun.2 ⟨cr, rfl⟩)
    · intro hw
      have h_loc_11357 : w ∈ exists_column_choice_for_det_product q := affine_ratios_subset_local_ring q hw
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
        ((h_le_2623 ⟨w, h_loc_11357⟩).1 ((house_zero_2 ⟨w, h_loc_11357⟩).1 hw))
      refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
      have h1 := congrArg Subtype.val hc
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at h1
      exact h1.symm
  have hmax : q.asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (bind_constants_eq_eval hcp) fun a => ⟨algebraMap L _ a, by simp⟩
  obtain ⟨D, h_loc_16134, hpres⟩ := h_loc_21030 L K V n b q z hn hmax hlo_136
  let DualDerivationBasis : Fin n → Derivation L (exists_column_choice_for_det_product q) (exists_column_choice_for_det_product q) := fun i => Derivation.mk'
    { toFun := fun r => ⟨D i r, mem_of_uniform_section_bounds.2 (hpres q le_rfl i r (mem_of_uniform_section_bounds.1 r.2))⟩
      map_add' := fun r s => Subtype.ext (by simp)
      map_smul' := fun c r => Subtype.ext (by simp) }
    (fun r s => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul]))
  have h_loc_9630 : ∀ a i, DualDerivationBasis a (t i) = if a = i then 1 else 0 := by
    intro a i
    apply Subtype.ext
    change D a (z i) = ((if a = i then (1 : exists_column_choice_for_det_product q) else 0 : exists_column_choice_for_det_product q) : K)
    rw [h_loc_16134.1 a i]
    split_ifs <;> rfl
  have h_loc_7548 : IsNoetherianRing (V.exists_chart_for_parameter_fiber b) := by
    classical
    exact isNoetherianRing_of_fg (R := L) ⟨Finset.univ.image f, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  have : IsNoetherianRing (exists_column_choice_for_det_product q) :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl (exists_column_choice_for_det_product q) h_loc_7548
  obtain ⟨-, hK⟩ := h_loc_4848 n L (exists_column_choice_for_det_product q) generated_degree_bound_of_free_polydisc t DualDerivationBasis hunit h_le_2623 h_loc_9630
  have : IsFractionRing (exists_column_choice_for_det_product q) K := IsFractionRing.of_field (R := exists_column_choice_for_det_product q) (K := K) fun w => by
    obtain ⟨a, s, ha, hs, -, rfl⟩ := exists_factor_of_residue_zero V b w
    exact ⟨⟨a, indicator_transform_mono q ha⟩, ⟨s, indicator_transform_mono q hs⟩, rfl⟩
  obtain ⟨A, φ, com_102, exi_115⟩ := hK K
  refine ⟨A, φ, com_102, fun G H e hG hH h_mem_1209 => ?_⟩
  have hxb : V.x b ≠ 0 := V.x_ne b
  have hX : V.x = fun a => V.x b * f a := funext fun a => (mul_div_cancel₀ _ hxb).symm
  have hY : y = fun a => y b * g a := funext fun a => (mul_div_cancel₀ _ hyb).symm
  have h_ne_zero_1114 : aeval V.x G = V.x b ^ e * aeval f G := by
    conv_lhs => rw [hX]
    exact eval_weighted_homogeneous_scale hG _ _
  have h_loc_17913 : aeval V.x H = V.x b ^ e * aeval f H := by
    conv_lhs => rw [hX]
    exact eval_weighted_homogeneous_scale hH _ _
  have h_loc_7876 : aeval y G = y b ^ e * aeval g G := by
    conv_lhs => rw [hY]
    exact eval_weighted_homogeneous_scale hG _ _
  have h_loc_11919 : aeval y H = y b ^ e * aeval g H := by
    conv_lhs => rw [hY]
    exact eval_weighted_homogeneous_scale hH _ _
  have h_loc_19813 : aeval g H ≠ 0 := by
    rw [h_loc_11919] at h_mem_1209
    exact right_ne_zero_of_mul h_mem_1209
  obtain ⟨v, wed_100⟩ := (hunit (h_loc_24101 H) (by rw [h_loc_23670]; exact h_loc_19813)).exists_right_inv
  have hv' : aeval f H * (v : K) = 1 := by
    rw [← h_loc_1022]
    exact congrArg Subtype.val wed_100
  have hfH : aeval f H ≠ 0 := left_ne_zero_of_mul_eq_one hv'
  have h_loc_2970 : (v : K) = (aeval f H)⁻¹ := eq_inv_of_mul_eq_one_right hv'
  have hr : ((h_loc_24101 G * v : exists_column_choice_for_det_product q) : K) = aeval V.x G / aeval V.x H := by
    rw [Subalgebra.coe_mul, h_loc_1022, h_loc_2970, h_ne_zero_1114, h_loc_17913]
    field_simp [pow_ne_zero e hxb]
  have h_loc_19380 : generated_degree_bound_of_free_polydisc (h_loc_24101 H) * generated_degree_bound_of_free_polydisc v = 1 := by rw [← map_mul, wed_100, map_one]
  rw [h_loc_23670] at h_loc_19380
  have h_loc_18561 : generated_degree_bound_of_free_polydisc (h_loc_24101 G * v) = aeval y G / aeval y H := by
    rw [map_mul, h_loc_23670, eq_inv_of_mul_eq_one_right h_loc_19380, h_loc_7876, h_loc_11919]
    field_simp [pow_ne_zero e hyb]
  obtain ⟨h, hφ⟩ := exi_115 (h_loc_24101 G * v)
  rw [← hr]
  exact ⟨h, hφ.trans h_loc_18561⟩

end intermediate_field_of_polynomial

theorem intermediate_field_of_polynomial : rational_point_condition := fun h_loc_21030 h_loc_4848 h_le_822 =>
  intermediate_field_of_polynomial.prime_specialization_of_uniformizer h_loc_21030 h_loc_4848 h_le_822

end w_arith.ValuedFieldExtensions_1
