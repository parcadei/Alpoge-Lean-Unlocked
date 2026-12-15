import P.ExistsCommonNumberField_M29126
import P.EventuallySiegelFamilyEstimate_M28151

noncomputable section
namespace w_arith.UniformTestBounds.AffineCoordinates
open has_bounded_polynomial_representation.V Polynomial SmoothCurve_1
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {R : Subring K}

def subring_pair_condition (C O : Subring L) : Prop := C ≤ O ∧ ∀ x ∈ O, ∃ s ∈ C, subring_element_condition O s ∧ s * x ∈ C

theorem subring_pair_condition.mono {C C' O : Subring L} (h : subring_pair_condition C O) (le : C ≤ C') (le' : C' ≤ O) : subring_pair_condition C' O :=
  ⟨le', fun x hx => let ⟨s, a, b, c⟩ := h.2 x hx; ⟨s, le a, b, le c⟩⟩

theorem place_condition_mul_unit {O : Subring L} {x y : L} (h : subring_element_condition O x) (h' : subring_element_condition O y) : subring_element_condition O (x * y) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv x y ▸ mul_mem h.2.2 h'.2.2⟩

theorem order_zero_inv {O : Subring L} {x : L} (h : subring_element_condition O x) : subring_element_condition O x⁻¹ :=
  ⟨inv_ne_zero h.1, h.2.2, (inv_inv x).symm ▸ h.2.1⟩

theorem subring_element_mono {O O' : Subring L} {x : L} (h : subring_element_condition O x) (le : O ≤ O') : subring_element_condition O' x :=
  ⟨h.1, le h.2.1, le h.2.2⟩

def finite_family_of_curried_bounds (c : AnalyticLocalSection K L m) : AnalyticLocalSection K L 0 := ⟨c.φ, c.z, c.G, c.h, none⟩

theorem prime_power_window_empty_of_le {Q : Fin m → PadicComplexValuation K L} {c : AnalyticLocalSection K L m} (g : c.Num_100 R Q) {R' : Subring K} (le : R ≤ R') :
    (finite_family_of_curried_bounds c).Num_100 R' Fin.elim0 :=
  ⟨g.tr, g.monic, g.degree, g.root, g.top, fun i j => ⟨le (g.coeff i j).1, le (g.coeff i j).2⟩, g.ne,
    let ⟨p, a, b⟩ := g.nodal; ⟨p, a, subring_element_mono b (coordinate_condition_of_subfield_le le subset_rfl)⟩, fun j => j.elim0, fun j => j.elim0⟩

theorem con_101 {t : Set L} {O : Subring L} (h : subring_pair_condition (gen R t) O) {x y z : L} (le : gen R {x, y, z} ≤ O) :
    ∃ s ∈ gen R t, subring_element_condition O s ∧ ∀ C, gen R t ≤ C → s⁻¹ ∈ C → gen R {x, y, z} ≤ C := by
  obtain ⟨a, a₁, a₂, a₃⟩ := h.2 x (le (coordinate_mem_generated_field (by simp)))
  obtain ⟨b, b₁, b₂, b₃⟩ := h.2 y (le (coordinate_mem_generated_field (by simp)))
  obtain ⟨c, c₁, c₂, c₃⟩ := h.2 z (le (coordinate_mem_generated_field (by simp)))
  refine ⟨a * b * c, mul_mem (mul_mem a₁ b₁) c₁, place_condition_mul_unit (place_condition_mul_unit a₂ b₂) c₂, fun C hC hs =>
    gen_mono_of_span_le.2 ⟨(gen_mono_of_span_le.1 hC).1, ?_⟩⟩
  have := a₂.1
  have := b₂.1
  have := c₂.1
  rintro _ (rfl | rfl | rfl)
  · convert mul_mem hs (hC (mul_mem (mul_mem a₃ b₁) c₁)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp
  · convert mul_mem hs (hC (mul_mem (mul_mem a₁ b₃) c₁)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp
  · convert mul_mem hs (hC (mul_mem (mul_mem a₁ b₁) c₃)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp

theorem integrality_of_power_relations {C : Subring L} {a x x' y p p' G G' : L} (ne : p' ≠ 0) (ha : a ∈ C) (k : a * y = x')
    (cr : x * p' = y * p) (v : subring_element_condition C (x / G)) (v' : subring_element_condition C (x' / G')) : p / G / (p' / G') ∈ C := by
  subst k
  convert mul_mem (mul_mem v.2.1 ha) v'.2.2 using 1
  obtain ⟨n₁, n₂⟩ := div_ne_zero_iff.1 v.1
  obtain ⟨n₃, n₄⟩ := div_ne_zero_iff.1 v'.1
  obtain ⟨h_le_2987, h_le_2583⟩ := mul_ne_zero_iff.1 n₃
  field_simp
  linear_combination -cr

theorem derivation_transport_condition {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] (f : B' ≃+* B)
    (hf : ∀ a, f (algebraMap A B' a) = algebraMap A B a) {δ : Derivation A B B} {δ' : Derivation A B' B'}
    (h₁ : relative_derivation_condition_1 δ) (h₁' : relative_derivation_condition_1 δ') (h₂' : mordell_derivation_hypothesis δ') : ∃ a, ∀ x, f (δ' x) = a * δ (f x) := by
  obtain ⟨δ'', h_arg_3547, -, k⟩ := eventually_siegel_family_estimate (RingEquiv.refl A) f hf h₁' h₂'
  obtain ⟨a, rfl⟩ := (witt_homogeneous_certificate.independence_bounds_of_model_lifting_jump.ring_algebra_condition_3 A B).2 δ δ'' h₁ h_arg_3547
  exact ⟨a, fun x => (k x).symm⟩

theorem derivations_cross_mul {s : Set L} {δ : Derivation R (gen R s) (gen R s)} (h₁ : relative_derivation_condition_1 δ) (d : Derivation K L L)
    (x y : gen R s) : (δ x).1 * d y.1 = (δ y).1 * d x.1 :=
  derivation_cross_mul h₁ d (gen R s).subtype (fun a => d.map_algebraMap a.1) x y

theorem exists_continuous_linear_equiv_uniformization {C C' : Subring L} (e : C = C') : ∃ f : C ≃+* C', ∀ x, (f x).1 = x.1 := by
  subst e
  exact ⟨.refl _, fun _ => rfl⟩

theorem exists_s_integer_to_valuation_subring {s t : Set L} (e : gen R t = gen R s) {δ : Derivation R (gen R s) (gen R s)}
    {δ' : Derivation R (gen R t) (gen R t)} (h₁ : relative_derivation_condition_1 δ) (h₁' : relative_derivation_condition_1 δ') (h₂' : mordell_derivation_hypothesis δ')
    (d : Derivation K L L) (x : gen R s) (x' : gen R t) :
    ∃ a ∈ gen R s, ∃ y, a * y = (δ' x').1 ∧ (δ x).1 * d x'.1 = y * d x.1 := by
  obtain ⟨f, hf⟩ := exists_continuous_linear_equiv_uniformization e
  obtain ⟨a, ha⟩ := derivation_transport_condition f (fun a => Subtype.ext ((hf _).trans
    ((coe_algebra_map_gen a).trans (coe_algebra_map_gen a).symm))) h₁ h₁' h₂'
  refine ⟨a, a.2, δ (f x'), ?_, ?_⟩
  · rw [← hf (δ' x'), ha, Subring.coe_mul]
  · rw [← hf x']
    exact derivations_cross_mul h₁ d x (f x')

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L]

theorem exi_100 (free : valuation_base_change_condition_1) {c : AnalyticLocalSection K L 0} (g : c.Num_100 R Fin.elim0) {s : L} (hs : s ∈ c.ring R) (ne : s ≠ 0) :
    ∃ c' : AnalyticLocalSection K L 0, c'.Num_100 R Fin.elim0 ∧ c'.φ = c.φ ∧ c'.val (derivative c'.G) = c.val (derivative c.G) ∧
      ∀ C, c'.ring R ≤ C ↔ c.ring R ≤ C ∧ s⁻¹ ∈ C := by
  obtain ⟨-, -, h₁, h₂, -⟩ := free K L 0 _ R c g
  obtain ⟨n, hn⟩ := (h₂ s).1 hs
  obtain ⟨p, -, hp, e⟩ := (h₁ _).1 hn
  let c' : AnalyticLocalSection K L 0 := { c with h := c.h * p }
  have v : c'.val c'.h = c.val c.h * (c.val c.h ^ n * s) := by rw [← e]; exact map_mul (aevalAeval c.φ c.z) _ _
  have h0 := g.ne
  have key : ∀ C, c'.ring R ≤ C ↔ c.ring R ≤ C ∧ s⁻¹ ∈ C := fun C => by
    refine ⟨fun le => ?_, fun ⟨le, hi⟩ => gen_mono_of_span_le.2 ⟨(gen_mono_of_span_le.1 le).1, ?_⟩⟩
    · have le' : gen R {c.φ, c.z} ≤ C := (coordinate_condition_of_subfield_le le_rfl (by rintro _ (rfl | rfl) <;> simp [c'])).trans le
      have a : (c.val c.h * (c.val c.h ^ n * s))⁻¹ ∈ C := v ▸ le (coordinate_mem_generated_field (by simp))
      have b : c.val c.h ∈ C :=
        le' (PolynomialIdeal_1.aeval_aeval_mem_subring (coordinate_mem_generated_field (by simp)) (coordinate_mem_generated_field (by simp)) fun i j => (g.coeff i j).2)
      refine ⟨gen_mono_of_span_le.2 ⟨(gen_mono_of_span_le.1 le).1, ?_⟩, ?_⟩
      · rintro _ (rfl | rfl | rfl)
        · exact le' (coordinate_mem_generated_field (by simp))
        · exact le' (coordinate_mem_generated_field (by simp))
        · convert mul_mem a (le' hn) using 1
          rw [SetLike.mem_coe]; congr! 1; field_simp
      · convert mul_mem a (pow_mem b (n + 1)) using 1
        field_simp
        ring
    · rintro _ (rfl | rfl | rfl)
      · exact le (coordinate_mem_generated_field (by simp [c']))
      · exact le (coordinate_mem_generated_field (by simp [c']))
      · have a : (c.val c.h)⁻¹ ∈ C := le (coordinate_mem_generated_field (by simp))
        rw [v, mul_inv, mul_inv, ← inv_pow]
        exact mul_mem a (mul_mem (pow_mem a n) hi)
  refine ⟨c', ⟨g.tr, g.monic, g.degree, g.root, g.top, fun i j => ⟨(g.coeff i j).1, ?_⟩, by rw [v]; simp [h0, ne],
    let ⟨p, a, b⟩ := g.nodal; ⟨p, a, subring_element_mono b ((key _).1 le_rfl).1⟩, fun j => j.elim0, fun j => j.elim0⟩,
    rfl, rfl, key⟩
  simp only [c', coeff_mul, finsetSum_coeff]
  exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (g.coeff _ _).2 (hp _ _)

theorem sta_101 (ring : chart_index_type) {c c' : AnalyticLocalSection K L 0} (g : c.Num_100 R Fin.elim0) (g' : c'.Num_100 R Fin.elim0)
    (e : c'.ring R = c.ring R) (d : Derivation K L L) (ne : d c'.φ ≠ 0) :
    d c.φ / c.val (derivative c.G) / (d c'.φ / c'.val (derivative c'.G)) ∈ c.ring R := by
  obtain ⟨⟨δ, h₁, -, u⟩, -⟩ := ring K L 0 _ R c g
  obtain ⟨⟨δ', h₁', h₂', u'⟩, -⟩ := ring K L 0 _ R c' g'
  obtain ⟨a, ha, y, k, cr⟩ := exists_s_integer_to_valuation_subring e h₁ h₁' h₂' d ⟨c.φ, coordinate_mem_generated_field (.inl rfl)⟩ ⟨c'.φ, coordinate_mem_generated_field (.inl rfl)⟩
  exact integrality_of_power_relations ne ha k cr (u _ rfl) (subring_element_mono (u' _ rfl) e.le)

theorem log_height_embedding_le (free : valuation_base_change_condition_1) (ring : chart_index_type) {Q : Fin m → PadicComplexValuation K L} {c c' : AnalyticLocalSection K L m} {R' : Subring K}
    (g : c.Num_100 R Q) (g' : c'.Num_100 R' Q) {O : Subring L} (l : subring_pair_condition (c.ring R) O) (l' : subring_pair_condition (c'.ring R') O)
    (d : Derivation K L L) (ne : d c'.φ ≠ 0) :
    d c.φ / c.val (derivative c.G) / (d c'.φ / c'.val (derivative c'.G)) ∈ O := by
  let S := O.comap (algebraMap K L)
  have le : R ≤ S := (gen_mono_of_span_le.1 l.1).1
  have le' : R' ≤ S := (gen_mono_of_span_le.1 l'.1).1
  have p : subring_pair_condition ((finite_family_of_curried_bounds c).ring S) O := l.mono (coordinate_condition_of_subfield_le le subset_rfl) (gen_mono_of_span_le.2 ⟨fun _ a => a, (gen_mono_of_span_le.1 l.1).2⟩)
  have p' : subring_pair_condition ((finite_family_of_curried_bounds c').ring S) O :=
    l'.mono (coordinate_condition_of_subfield_le le' subset_rfl) (gen_mono_of_span_le.2 ⟨fun _ a => a, (gen_mono_of_span_le.1 l'.1).2⟩)
  obtain ⟨s, s₁, s₂, s₃⟩ := con_101 p p'.1
  obtain ⟨c₁, g₁, a₁, b₁, k₁⟩ := exi_100 free (prime_power_window_empty_of_le g le) s₁ s₂.1
  have o₁ := (k₁ O).2 ⟨p.1, s₂.2.2⟩
  have i₁ := s₃ _ ((k₁ _).1 le_rfl).1 ((k₁ _).1 le_rfl).2
  obtain ⟨t, t₁, t₂, t₃⟩ := con_101 p' o₁
  obtain ⟨c₂, g₂, a₂, b₂, k₂⟩ := exi_100 free g₁ (i₁ t₁) t₂.1
  obtain ⟨c₃, g₃, a₃, b₃, k₃⟩ := exi_100 free (prime_power_window_empty_of_le g' le') t₁ t₂.1
  have e₂ := (k₂ _).1 le_rfl
  have e₃ := (k₃ _).1 le_rfl
  have := sta_101 ring g₂ g₃ (le_antisymm ((k₃ _).2 ⟨i₁.trans e₂.1, e₂.2⟩) ((k₂ _).2 ⟨t₃ _ e₃.1 e₃.2, e₃.2⟩)) d
    (a₃ ▸ ne)
  rw [a₃, b₃, a₂, b₂, a₁, b₁] at this
  exact (k₂ O).2 ⟨o₁, t₂.2.2⟩ this

end w_arith.UniformTestBounds.AffineCoordinates
