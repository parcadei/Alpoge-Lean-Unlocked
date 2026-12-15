import P.EvalWeightedHomogeneousScale_M31327

namespace w_arith.UniformTestBounds.IntegralValuationRing
open has_bounded_polynomial_representation.V IsLocalRing Polynomial ValuationSubmonoids PolynomialValuation_11

theorem exists_prime_le_of_derivative_det_not_mem {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] (q P : Ideal S) [q.IsPrime]
    [P.IsPrime] (le : q ≤ P) [IsIntegrallyClosed (R ⧸ q.under R)] (n : Ideal R) [n.IsPrime] (h1 : q.under R ≤ n)
    (h2 : n ≤ P.under R) : ∃ r : Ideal S, r.IsPrime ∧ q ≤ r ∧ r ≤ P ∧ r.under R = n := by
  have := Ideal.isPrime_map_quotientMk_of_isPrime le
  have := Ideal.isPrime_map_quotientMk_of_isPrime h1
  obtain ⟨r, h_loc_4849, _, o⟩ := (P.map (Ideal.Quotient.mk q)).exists_ideal_le_liesOver_of_le
    (p := n.map (Ideal.Quotient.mk (q.under R))) (q := (P.map (Ideal.Quotient.mk q)).under _)
    (Ideal.map_le_iff_le_comap.2 fun g hg => Ideal.mem_map_of_mem (Ideal.Quotient.mk q) (h2 hg))
  refine ⟨r.comap (Ideal.Quotient.mk q), inferInstance, Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _),
    (Ideal.comap_mono h_loc_4849).trans (Ideal.comap_map_mk le).le, ?_⟩
  rw [← Ideal.comap_map_mk h1, o.over]
  rfl

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U : ValuationSubring L} {φ : L}

theorem aeval_mem_of_integral_coeffs (g : W[X]) : aeval φ (g.map W.subtype) ∈ preserves_product_and_polynomial_of_approx W.toSubring φ := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, coeff_map]
  exact mul_mem (algebra_map_mem_approximation (g.coeff i).2) (pow_mem mem_approximation_ring _)

variable (W φ) in
noncomputable def ev : W[X] →+* preserves_product_and_polynomial_of_approx W.toSubring φ :=
  ((aeval φ : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom W.subtype)).codRestrict _ aeval_mem_of_integral_coeffs

theorem eval_eq_aeval_map_subtype (g : W[X]) : (ev W φ g : L) = aeval φ (g.map W.subtype) := rfl

theorem ev_const (c : W) : (ev W φ (C c) : L) = algebraMap K L c := by simp [eval_eq_aeval_map_subtype]

theorem ev_variable : (ev W φ X : L) = φ := by simp [eval_eq_aeval_map_subtype]

theorem integral_matrix_eval_bound : (ev W φ).IsIntegral := fun b => by
  obtain ⟨p, pm, base_bound_of_witness⟩ := mem_integral_closure_adjoin_iff.1 b.2
  have : gen W.toSubring {φ} ≤ ((Subring.subtype _).comp (ev W φ)).range :=
    gen_mono_of_span_le.2 ⟨fun a ha => ⟨C ⟨a, ha⟩, ev_const _⟩, Set.singleton_subset_iff.2 ⟨X, ev_variable⟩⟩
  obtain ⟨q, e, -, map_mod_principal⟩ := lifts_and_natDegree_eq_and_monic (f := (Subring.subtype _).comp (ev W φ))
    ((lifts_iff_coeff_lifts _).2 fun n => by rw [coeff_map]; exact this (p.coeff n).2) (pm.map (algebraMap _ L))
  refine ⟨q, map_mod_principal, Subtype.ext ((hom_eval₂ q (ev W φ) (Subring.subtype _) b).trans ?_)⟩
  rw [← eval_map, e, eval_map]
  exact base_bound_of_witness

theorem pow_dvd_of_mem_sup_span (V : ValuationExtensionWithFrame L W) (mem_range_iff_mul_vec_eq : φ ∈ V.V) (tr : Transcendental K φ)
    (h : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a))
    (hp : ∀ p : K[X], aeval φ p ∈ V.V → ∀ n, p.coeff n ∈ W) (g : W[X]) :
    ∃ c : W, C c ∣ g ∧ V.V.valuation (ev W φ g) = V.V.valuation (ev W φ (C c)) := by
  rcases eq_or_ne g 0 with rfl | symmetric_shear_conjugation
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨a, ha⟩ := h (ev W φ g)
  have scale_by_seven_fifths : a ∈ W := (V.above a).1 ((V.V.valuation_le_one_iff _).1
    (ha ▸ (V.V.valuation_le_one_iff _).2 (mem_of_section_frame V.above mem_range_iff_mul_vec_eq (ev W φ g).2)))
  have a0 : a ≠ 0 := fun e => tr ⟨g.map W.subtype, (Polynomial.map_ne_zero_iff W.subtype_injective).2 symmetric_shear_conjugation,
    by simpa [e, eval_eq_aeval_map_subtype] using ha⟩
  refine ⟨⟨a, scale_by_seven_fifths⟩, (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_, by rw [ev_const, ha]⟩
  have := hp (g.map W.subtype * C a⁻¹) (by
    rw [map_mul, aeval_C, map_inv₀, ← div_eq_mul_inv, div_mem_iff_valuation_le _ (by simpa using a0), ← ha, eval_eq_aeval_map_subtype]) i
  rw [coeff_mul_C, coeff_map] at this
  exact ⟨⟨_, this⟩, Subtype.ext (by
    change _ = a * ((g.coeff i : K) * a⁻¹)
    field_simp)⟩

def exists_balanced_affine_rescaling (hU : UniformSectionFrameBounds W U) (h : φ ∈ U) : Ideal (preserves_product_and_polynomial_of_approx W.toSubring φ) :=
  (maximalIdeal U).comap ((preserves_product_and_polynomial_of_approx W.toSubring φ).subtype.codRestrict U fun y => mem_of_section_frame hU h y.2)

instance (hU : UniformSectionFrameBounds W U) (h : φ ∈ U) : (exists_balanced_affine_rescaling hU h).IsPrime := Ideal.comap_isPrime _ _

theorem mem_center_iff_valuation_lt_one {hU : UniformSectionFrameBounds W U} {h : φ ∈ U} {y} : y ∈ exists_balanced_affine_rescaling hU h ↔ U.valuation y < 1 := U.valuation_lt_one_iff _

variable (U) in
def small {T : ValuationSubring L} (hT : UniformSectionFrameBounds W T) (h : φ ∈ T) : Ideal (preserves_product_and_polynomial_of_approx W.toSubring φ) where
  carrier := {y | ∀ s ∈ den W U φ, T.valuation y < T.valuation s}
  zero_mem' s hs := by
    have s0 : s ≠ 0 := fun z => by simpa [z] using hs.2
    simpa [zero_lt_iff] using s0
  add_mem' a b s hs := T.valuation.map_add_lt (a s hs) (b s hs)
  smul_mem' c y a s hs := by
    rw [smul_eq_mul, Subring.coe_mul, map_mul]
    exact (mul_le_of_le_one_left' ((T.valuation_le_one_iff _).2 (mem_of_section_frame hT h c.2))).trans_lt (a s hs)

instance {T : ValuationSubring L} (hT : UniformSectionFrameBounds W T) (h : φ ∈ T) : (small U hT h).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun c => (c 1 (one_mem _)).false, fun {x y} c => ?_⟩
  by_contra! d
  obtain ⟨s, hs⟩ := not_forall.1 d.1
  obtain ⟨t, ht⟩ := not_forall.1 d.2
  rw [Classical.not_imp, not_lt] at hs ht
  have := c _ (mul_mem hs.1 ht.1)
  rw [Subring.coe_mul, map_mul, map_mul] at this
  exact this.not_ge (mul_le_mul' hs.2 ht.2)

theorem exists_uniform_section_witness (z : valuation_subring_finite_subcover) (hU : UniformSectionFrameBounds W U) (hφ : φ ∈ U) (V : ValuationExtensionWithFrame L W) (mem_range_iff_mul_vec_eq : TranslatedFrame K V.V φ)
    (G : ∀ g : W[X], ∃ c : W, C c ∣ g ∧ V.V.valuation (ev W φ g) = V.V.valuation (ev W φ (C c))) :
    ∃ T ∈ exists_bounded_irreducible_cover W φ, exists_column_choice_for_det_product W φ U ≤ T.V.toSubring ∧ ∀ t ∈ den W T.V φ, ∃ s ∈ den W U φ,
      V.V.valuation s ≤ V.V.valuation t := by
  let _ := (ev W φ).toAlgebra
  have : Algebra.IsIntegral W[X] (preserves_product_and_polynomial_of_approx W.toSubring φ) := ⟨integral_matrix_eval_bound⟩
  set q := small U V.above mem_range_iff_mul_vec_eq.1
  let p : Ideal W := (q.under W[X]).comap C
  have e : p.map C = q.under W[X] := le_antisymm Ideal.map_comap_le fun g hg => by
    obtain ⟨c, d, hc⟩ := G g
    exact Ideal.mem_of_dvd _ d (Ideal.mem_map_of_mem _ fun s hs => hc.ge.trans_lt (hg s hs))
  have : ValuationRing (W ⧸ p) := Function.Surjective.valuationRing _ Ideal.Quotient.mk_surjective
  have : IsIntegrallyClosed (W[X] ⧸ q.under W[X]) :=
    .of_equiv (p.polynomialQuotientEquivQuotientPolynomial.trans (Ideal.quotEquivOfEq e))
  have ne : ∀ {T : ValuationSubring L} (hT : UniformSectionFrameBounds W T) (h : φ ∈ T) (y : preserves_product_and_polynomial_of_approx W.toSubring φ),
      ¬ T.valuation y < 1 → (y : L) ∈ den W T φ := fun {T} hT h y hy =>
    ⟨y.2, ((T.valuation_le_one_iff _).2 (mem_of_section_frame hT h y.2)).not_lt_iff_eq.1 hy⟩
  obtain ⟨r, _, exists_positive_trace_ratio, h_loc_4849, o⟩ := exists_prime_le_of_derivative_det_not_mem q (exists_balanced_affine_rescaling hU hφ)
    (fun y hy => mem_center_iff_valuation_lt_one.2 (by_contra fun c => (hy _ (ne hU hφ y c)).false)) ((exists_balanced_affine_rescaling V.above mem_range_iff_mul_vec_eq.1).under W[X])
    (Ideal.comap_mono fun y hy => mem_center_iff_valuation_lt_one.2 (by simpa using hy 1 (one_mem _))) fun g hg => by
      obtain ⟨c, d, hc⟩ := G g
      refine Ideal.mem_of_dvd _ d ((mem_center_iff_valuation_lt_one (hU := hU) (h := hφ)).2 ?_)
      have := hc.ge.trans_lt ((mem_center_iff_valuation_lt_one (hU := V.above) (h := mem_range_iff_mul_vec_eq.1)).1 hg)
      rwa [ev_const, valuation_lt_one_transfer V.above, ← valuation_lt_one_transfer hU, ← ev_const (φ := φ)] at this
  obtain ⟨T, le, ψ, h1, h2⟩ := (z L).1 (preserves_product_and_polynomial_of_approx W.toSubring φ) (AlgebraicClosure r.ResidueField)
    ((algebraMap r.ResidueField _).comp (algebraMap _ _))
  have hr : ∀ y : preserves_product_and_polynomial_of_approx W.toSubring φ, T.valuation y < 1 ↔ y ∈ r := fun y => by
    rw [← h2 ⟨y, le y.2⟩, h1, RingHom.comp_apply, _root_.map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  have hg : ∀ g, T.valuation (ev W φ g) < 1 ↔ V.V.valuation (ev W φ g) < 1 := fun g =>
    (hr _).trans ((SetLike.ext_iff.1 o g).trans (mem_center_iff_valuation_lt_one (hU := V.above) (h := mem_range_iff_mul_vec_eq.1)))
  have hT : UniformSectionFrameBounds W T := fun a => ⟨fun ha => by_contra fun c => by
    have := hg (C ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left c⟩)
    rw [ev_const, valuation_lt_one_iff_eq_zero_or_inv_not_mem_1, valuation_lt_one_iff_eq_zero_or_inv_not_mem_1, map_inv₀, inv_inv, V.above] at this
    exact (this.2 (.inr c)).elim (fun z => c (by simp_all)) fun n => n ha, fun ha => le (algebra_map_mem_approximation ha)⟩
  have h_mem_188 : φ ∈ T := le mem_approximation_ring
  have affine_combination_mem_target : TranslatedFrame K T φ := by_contra fun c => by
    obtain ⟨a, ha, l⟩ := integral_polynomial_extension_lemma hT h_mem_188 c
    have := hg (X - C ⟨a, ha⟩)
    rw [map_sub, AddSubgroupClass.coe_sub, ev_variable, ev_const] at this
    exact (mem_range_iff_mul_vec_eq.2 a).not_gt (this.1 l)
  refine ⟨⟨T, hT, φ, affine_combination_mem_target⟩, affine_combination_mem_target, by_contra fun c => ?_, fun t ht => by_contra fun c => ?_⟩
  · obtain ⟨s, hs, l⟩ := exists_local_integral_of_valuation_mem hφ le c
    exact (mem_center_iff_valuation_lt_one.1 (h_loc_4849 ((hr ⟨s, hs.1⟩).1 l))).ne hs.2
  · exact ((hr ⟨t, ht.1⟩).2 (exists_positive_trace_ratio fun s hs => not_le.1 fun l => c ⟨s, hs, l⟩)).ne ht.2

end w_arith.UniformTestBounds.IntegralValuationRing
