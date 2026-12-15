import P.ValueDirectSumGeLogCard_M55388
import P.ReducePrimePowMul_M69557

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V Polynomial SmoothCurve_1
open scoped Polynomial.Bivariate

namespace PolynomialIdeal_1
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {R : Subring K}

theorem exists_common_number_field {p : K[X][Y]} (h : ∀ i j, (p.coeff i).coeff j ∈ R) :
    ∃ q : R[X][Y], q.map (mapRingHom R.subtype) = p := by
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => ?_))
  exact ⟨⟨_, h i j⟩, rfl⟩

theorem coe_aeval_aeval {s : Set L} (x y : gen R s) (p : R[X][Y]) :
    ((aevalAeval x y p : gen R s) : L) = aevalAeval (x : L) (y : L) (p.map (mapRingHom R.subtype)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Subring.coe_add, hp, hq]
  | monomial n a =>
    rw [map_monomial, evaluation_monomial, evaluation_monomial, Subring.coe_mul, Subring.coe_pow]
    congr 1
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Subring.coe_add, hp, hq]
    | monomial n a => simp [coe_algebra_map_gen]

theorem adjoin_top_of_base_extension {s : Set L} (t : Set (gen R s)) (h : ∀ x : gen R s, x.1 ∈ s → x ∈ t) : Algebra.adjoin R t = ⊤ := by
  have : gen R s ≤ (Algebra.adjoin R t).toSubring.map (gen R s).subtype := gen_mono_of_span_le.2
    ⟨fun a ha => ⟨_, (Algebra.adjoin R t).algebraMap_mem ⟨a, ha⟩, rfl⟩,
      fun x hx => ⟨⟨x, coordinate_mem_generated_field hx⟩, Algebra.subset_adjoin (h _ hx), rfl⟩⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, e⟩ := this x.2
  rwa [← Subtype.ext e]

theorem is_unit_of_subring_condition {C : Subring L} {x : C} (h : subring_element_condition C x.1) : IsUnit x :=
  .of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.1))

theorem aeval_aeval_mem_subring {s : Set L} {x y : L} (hx : x ∈ gen R s) (hy : y ∈ gen R s) {p : K[X][Y]}
    (h : ∀ i j, (p.coeff i).coeff j ∈ R) : aevalAeval x y p ∈ gen R s := by
  obtain ⟨q, rfl⟩ := exists_common_number_field h
  rw [← coe_aeval_aeval ⟨x, hx⟩ ⟨y, hy⟩]
  exact Subtype.property _

theorem exists_local_derivation {Q : Fin m → PadicComplexValuation K L} {c : AnalyticLocalSection K L m} (g : c.Num_100 R Q) (hG : ∀ p, c.val p = 0 ↔ c.G ∣ p)
    (ne : c.val (derivative c.G) ≠ 0) : ∃ δ : Derivation R (c.ring R) (c.ring R), relative_derivation_condition_1 δ ∧ mordell_derivation_hypothesis δ ∧
      ∀ y : c.ring R, y.1 = c.φ → subring_element_condition (c.ring R) ((δ y).1 / c.val (derivative c.G)) := by
  obtain ⟨G, h_loc_16674⟩ := exists_common_number_field fun i j => (g.coeff i j).1
  obtain ⟨h, common_divisor_coordinates⟩ := exists_common_number_field fun i j => (g.coeff i j).2
  let x : c.ring R := ⟨c.φ, coordinate_mem_generated_field (by simp)⟩
  let y : c.ring R := ⟨c.z, coordinate_mem_generated_field (by simp)⟩
  let w : c.ring R := ⟨(c.val c.h)⁻¹, coordinate_mem_generated_field (by simp)⟩
  have v : ∀ p : R[X][Y], (aevalAeval x y p).1 = c.val (p.map (mapRingHom R.subtype)) := coe_aeval_aeval x y
  have inj : Function.Injective (mapRingHom R.subtype) := map_injective _ Subtype.val_injective
  obtain ⟨δ, h₁, h₂, h₃⟩ := hypersurface_second_derivative_identity x y w G h (fun p => by
      rw [Subtype.ext_iff, v, ← map_dvd_map _ inj (monic_of_injective inj (h_loc_16674 ▸ g.monic)), h_loc_16674, ← hG]; rfl)
    (Subtype.ext (by rw [Subring.coe_mul, v, common_divisor_coordinates]; exact inv_mul_cancel₀ g.ne))
    (adjoin_top_of_base_extension _ (by rintro ⟨_, _⟩ (rfl | rfl | rfl) <;> simp [x, y, w])) (by
      obtain ⟨p, rfl | rfl | rfl, hp⟩ := g.nodal
      · exact ⟨_, .inl rfl, is_unit_of_subring_condition (by rwa [v, ← hypersurface_inr_map, h_loc_16674])⟩
      · exact ⟨_, .inr (.inl rfl), is_unit_of_subring_condition (by rwa [v, ← derivative_map, h_loc_16674])⟩
      · refine ⟨_, .inr (.inr rfl), is_unit_of_subring_condition ?_⟩
        simp only [v, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, ← hypersurface_inr_map, ← derivative_map, h_loc_16674]
        exact hp)
  refine ⟨δ, h₁, h₂, fun y' e => ?_⟩
  rw [show y' = x from Subtype.ext e, h₃, Subring.coe_mul, v, v, ← derivative_map, h_loc_16674, common_divisor_coordinates, mul_div_cancel_left₀ _ ne]
  exact ⟨g.ne, common_divisor_coordinates ▸ v h ▸ Subtype.property _, w.2⟩

theorem pol_103 (P : PadicComplexValuation K L) (a : K) : P.1 (algebraMap K L a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (P.2.2 a h).le

theorem unbounded_at_other_place {Q : Fin m → PadicComplexValuation K L} {c : AnalyticLocalSection K L m} (g : c.Num_100 R Q) {j : Fin m} (h : c.sum_abs_log_finite_places_le ≠ some j) :
    ¬ ∀ z ∈ c.ring R, (Q j).1 z ≤ 1 := fun H => by
  rcases g.off j h with e | e
  · exact e.not_ge (H _ (coordinate_mem_generated_field (by simp)))
  · have := H (c.val c.h)⁻¹ (coordinate_mem_generated_field (by simp))
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using g.ne))] at this
    exact e.not_ge this

variable [IsAlgClosed K] [Mie_100 K L]

theorem exists_etale_principal_quotient {Q : Fin m → PadicComplexValuation K L} {c : AnalyticLocalSection K L m} (g : c.Num_100 R Q) : ∃ a : c.ring R, a.1 = c.alg_hom_eq_of_separable_pow Q ∧ a ≠ 0 ∧
    Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
      ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1 := by
  rcases e : c.sum_abs_log_finite_places_le with _ | j
  · refine ⟨1, by simp [AnalyticLocalSection.alg_hom_eq_of_separable_pow, e], one_ne_zero, ?_, fun y => iff_of_true (by simp) fun j H => ?_⟩
    · have : Subsingleton (c.ring R ⧸ Ideal.span {(1 : c.ring R)}) := by simp
      have : IsLocalization.Away (0 : R) (c.ring R ⧸ Ideal.span {(1 : c.ring R)}) :=
        .mk _ (isUnit_of_subsingleton _) (fun _ => ⟨0, 0, Subsingleton.elim _ _⟩) fun _ _ _ => ⟨1, by simp⟩
      exact .of_isLocalizationAway (0 : R)
    · exact (unbounded_at_other_place g (by simp [e]) H).elim
  obtain ⟨-, on, hz⟩ := g.point j e
  have complex_linear_part_basis : c.alg_hom_eq_of_separable_pow Q = c.φ - algebraMap K L ((Q j).ev c.φ) := by simp [AnalyticLocalSection.alg_hom_eq_of_separable_pow, e]
  have all : ∀ z ∈ c.ring R, (Q j).1 z ≤ 1 := fun z hz => (gen_mono_of_span_le (C := (Q j).1.valuationSubring.toSubring)).2
    ⟨fun a _ => pol_103 _ a, fun y hy => (on y hy).1⟩ hz
  let a : c.ring R := ⟨c.alg_hom_eq_of_separable_pow Q, complex_linear_part_basis ▸ sub_mem (coordinate_mem_generated_field (by simp)) (algebra_map_mem_gen_1 (on _ (by simp)).2)⟩
  have a0 : c.alg_hom_eq_of_separable_pow Q ≠ 0 := fun z => g.tr (by rw [sub_eq_zero.1 (complex_linear_part_basis.symm.trans z)]; exact isAlgebraic_algebraMap _)
  have lt : ∀ y ∈ Ideal.span {a}, (Q j).1 y.1 < 1 := fun y hy => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [Subring.coe_mul, map_mul]
    exact (mul_le_of_le_one_left' (all _ b.2)).trans_lt
      ((congrArg (Q j).1 complex_linear_part_basis).trans_lt ((Q j).from_spec_eval_of_is_affine_open (on _ (by simp)).1))
  let π := Ideal.Quotient.mk (Ideal.span {a})
  let S : Subring L := ((π.comp (algebraMap R _)).range.comap π).map (c.ring R).subtype
  have mem : ∀ (y : c.ring R) (r : R), (y.1 - algebraMap K L r) / c.alg_hom_eq_of_separable_pow Q ∈ c.ring R → y.1 ∈ S := fun y r h =>
    ⟨y, ⟨r, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2
      ⟨⟨_, h⟩, Subtype.ext (div_mul_cancel₀ _ a0)⟩)).symm⟩, rfl⟩
  have out : ∀ y : c.ring R, y.1 ∈ S → ∃ r : R, y - algebraMap R _ r ∈ Ideal.span {a} := by
    rintro y ⟨y', ⟨r, hr⟩, e⟩
    exact ⟨r, Ideal.Quotient.eq.1 (Subtype.ext e ▸ hr.symm)⟩
  have cs : ∀ r ∈ R, algebraMap K L r ∈ S := fun r hr => mem ⟨_, algebra_map_mem_gen_1 hr⟩ ⟨r, hr⟩ (by simp)
  have s₁ : c.φ ∈ S := mem ⟨_, coordinate_mem_generated_field (by simp)⟩ ⟨_, (on c.φ (by simp)).2⟩ (by simp [← complex_linear_part_basis, a0])
  have s₂ : c.z ∈ S := mem ⟨_, coordinate_mem_generated_field (by simp)⟩ ⟨_, (on c.z (by simp)).2⟩ hz
  have hm : c.val c.h ∈ c.ring R := aeval_aeval_mem_subring (coordinate_mem_generated_field (by simp)) (coordinate_mem_generated_field (by simp)) fun i j => (g.coeff i j).2
  have s₃ : (c.val c.h)⁻¹ ∈ S := by
    have hi : (c.val c.h)⁻¹ ∈ c.ring R := coordinate_mem_generated_field (by simp)
    obtain ⟨r, hr⟩ := out ⟨_, hm⟩ ((gen_mono_of_span_le (s := {c.φ, c.z})).2 ⟨cs, by rintro _ (rfl | rfl) <;> assumption⟩
      (aeval_aeval_mem_subring (coordinate_mem_generated_field (by simp)) (coordinate_mem_generated_field (by simp)) fun i j => (g.coeff i j).2))
    have e₁ := (Q j).ev_mul_congr (all _ hm) (all _ hi)
    rw [mul_inv_cancel₀ g.ne, (Q j).eval_eq_quadratic_remainder (a := 1) (by simp), (Q j).eval_eq_quadratic_remainder (a := r) (lt _ hr)] at e₁
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hr
    have hb' : b.1 * c.alg_hom_eq_of_separable_pow Q = c.val c.h - algebraMap K L r := congrArg Subtype.val hb
    have e₂ := congrArg (algebraMap K L) e₁
    rw [map_one, map_mul] at e₂
    have hr' := (on (c.val c.h)⁻¹ (by simp)).2
    generalize (Q j).ev (c.val c.h)⁻¹ = r' at e₂ hr'
    refine mem ⟨_, hi⟩ ⟨_, hr'⟩ ?_
    convert neg_mem (mul_mem (mul_mem hi (algebra_map_mem_gen_1 hr')) b.2) using 1
    have := g.ne
    field_simp
    linear_combination e₂ + algebraMap K L r' * hb'
  have lie_bracket_intertwining : ∀ y : c.ring R, ∃ r : R, y - algebraMap R _ r ∈ Ideal.span {a} := fun y =>
    out y (gen_mono_of_span_le.2 ⟨cs, by rintro _ (rfl | rfl | rfl) <;> assumption⟩ y.2)
  have zero : ∀ r : R, (Q j).1 (algebraMap K L r) < 1 → r = 0 := fun r h =>
    Subtype.ext (by_contra fun n => h.ne ((Q j).2.2 _ n))
  refine ⟨a, rfl, fun z => a0 (congrArg Subtype.val z), ?_, fun y => ⟨fun hy j' H => ?_, fun H => ?_⟩⟩
  · refine .of_equiv (AlgEquiv.ofBijective (Algebra.ofId R _)
      ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun y => ?_⟩)
    · exact zero r (lt _ (Ideal.Quotient.eq_zero_iff_mem.1 hr))
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, hr⟩ := lie_bracket_intertwining y
      exact ⟨r, (Ideal.Quotient.eq.2 hr).symm⟩
  · obtain rfl : j = j' := by_contra fun n => unbounded_at_other_place g (by simpa [e] using n) H
    exact lt y hy
  · obtain ⟨r, hr⟩ := lie_bracket_intertwining y
    have := (Q j).1.map_sub_lt (H j all) (lt _ hr)
    obtain rfl := zero r (by simpa [coe_algebra_map_gen] using this)
    simpa using hr

end PolynomialIdeal_1

theorem chart_index_of_projective_tests (h : ProjectivePolynomialTests) : chart_index_type := by
  intro K L _ _ _ _ _ _ m Q R c g
  obtain ⟨h₁, h₂, -⟩ := h.coordinate_fiber K L m Q R c g
  exact ⟨PolynomialIdeal_1.exists_local_derivation g h₁ h₂, PolynomialIdeal_1.exists_etale_principal_quotient g⟩

end w_arith.UniformTestBounds
