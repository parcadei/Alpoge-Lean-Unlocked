import P.UniformEndpointHypotheses_M64048

noncomputable section
namespace w_arith.UniformTestBounds.ExtensionValuation
open has_bounded_polynomial_representation.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry SmoothCurve_1 Limits
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Δ : ApproximateRootTranslations K L m} {R : Subring K} {Q : Fin m → PadicComplexValuation K L}
  {E M : Type} [Field E] [Field M] [Algebra E M] {P : Set (ValuationSubring M)} (φ : DifferentialMatrixModel Δ R Q E P)

abbrev ring (b : Bool) : Subring M := preserves_product_and_polynomial_of_approx (⊤ : Subring E) (if b then φ.x⁻¹ else φ.x)

def exists_residue_specialization (b : Bool) : Δ.ring R b →+* ring φ b := (φ.χ b).codRestrict _ fun y => (φ.range b).le (coordinate_mem_generated_field ⟨y, rfl⟩)

def estimate_of_single_depth_weight (b : Bool) : E →+* ring φ b := (algebraMap E M).codRestrict _ fun _ => (φ.range b).le (algebra_map_mem_gen_1 trivial)

theorem subtype_comp_scalar_map (b : Bool) : (ring φ b).subtype.comp (estimate_of_single_depth_weight φ b) = algebraMap E M := RingHom.ext fun _ => rfl

theorem principal_algebra_map_square (b : Bool) : IsPushout (CommRingCat.ofHom φ.ψ) (CommRingCat.ofHom (algebraMap R (Δ.ring R b)))
    (CommRingCat.ofHom (estimate_of_single_depth_weight φ b)) (CommRingCat.ofHom (exists_residue_specialization φ b)) := by
  let := φ.ψ.toAlgebra
  have H := CommRingCat.isPushout_tensorProduct R E (Δ.ring R b)
  have w : CommRingCat.ofHom (algebraMap R E) ≫ CommRingCat.ofHom (estimate_of_single_depth_weight φ b) =
      CommRingCat.ofHom (algebraMap R (Δ.ring R b)) ≫ CommRingCat.ofHom (exists_residue_specialization φ b) :=
    CommRingCat.hom_ext (RingHom.ext fun a => Subtype.ext (φ.const b a).symm)
  let Λ := H.desc _ _ w
  have h1 : ∀ a, Λ (a ⊗ₜ 1) = estimate_of_single_depth_weight φ b a := fun a => ConcreteCategory.congr_hom (H.inl_desc _ _ w) a
  have h2 : ∀ y, Λ (1 ⊗ₜ y) = exists_residue_specialization φ b y := fun y => ConcreteCategory.congr_hom (H.inr_desc _ _ w) y
  have : IsIso Λ := by
    refine (ConcreteCategory.isIso_iff_bijective Λ).2 ⟨?_, fun z => ?_⟩
    · refine Function.Injective.of_comp (f := Subtype.val) (φ.inj b ((ring φ b).subtype.comp Λ.hom) fun a y => ?_)
      have : a ⊗ₜ[R] y = (a ⊗ₜ 1) * (1 ⊗ₜ y) := by simp
      rw [this, map_mul]
      exact congrArg₂ (· * ·) (congrArg Subtype.val (h1 a)) (congrArg Subtype.val (h2 y))
    · have : ring φ b ≤ ((ring φ b).subtype.comp Λ.hom).range := (φ.range b).ge.trans (gen_mono_of_span_le.2
        ⟨fun a _ => ⟨_, congrArg Subtype.val (h1 a)⟩, fun _ ⟨y, e⟩ => ⟨_, (congrArg Subtype.val (h2 y)).trans e⟩⟩)
      obtain ⟨t, e⟩ := this z.2
      exact ⟨t, Subtype.ext e⟩
  exact H.of_iso (.refl _) (.refl _) (.refl _) (asIso Λ) (by simp [RingHom.algebraMap_toAlgebra]) (by simp)
    ((H.inl_desc _ _ w).trans (Category.id_comp _).symm) ((H.inr_desc _ _ w).trans (Category.id_comp _).symm)

theorem exists_common_field_of_same_relations {d : Derivation K L L} {k : ℕ} (g : Δ.Num_100 R Q d k) : ∃ (D : Subring (L × M))
    (i : ∀ b, Δ.ring R b →+* D), Function.Injective ((RingHom.fst L M).comp D.subtype) ∧
      ∀ b y, (i b y).1 = (y.1, φ.χ b y) := by
  have pair_eq_code_of_equality : Δ.f ≠ 0 := g.tr.ne_zero
  let v : Δ.ring R true := ⟨Δ.f⁻¹, (g.mem true).2⟩
  have wed_100 : v.1 * Δ.f = 1 := inv_mul_cancel₀ pair_eq_code_of_equality
  have hx : φ.χ true v * φ.x = 1 := by simpa using (φ.overlap 1 v 1 (by simp [wed_100])).symm
  have hv' : ∀ n : ℕ, v.1 ^ n * Δ.f ^ n = 1 := fun n => by rw [← mul_pow, wed_100, one_pow]
  have hx' : ∀ n : ℕ, φ.χ true v ^ n * φ.x ^ n = 1 := fun n => by rw [← mul_pow, hx, one_pow]
  let D : Subring (L × M) :=
    { carrier := {z | ∃ (n : ℕ) (y : Δ.ring R true), z.1 = y.1 * Δ.f ^ n ∧ z.2 = φ.χ true y * φ.x ^ n}
      mul_mem' := fun ⟨n, y, a, b⟩ ⟨n', y', a', b'⟩ => ⟨n + n', y * y', by
        rw [Prod.fst_mul, a, a', Subring.coe_mul]; ring, by rw [Prod.snd_mul, b, b', map_mul]; ring⟩
      one_mem' := ⟨0, 1, by simp, by simp⟩
      add_mem' := fun ⟨n, y, a, b⟩ ⟨n', y', a', b'⟩ => ⟨n + n', y * v ^ n' + y' * v ^ n, by
        rw [Prod.fst_add, a, a']; push_cast
        linear_combination (-y.1 * Δ.f ^ n) * hv' n' - y'.1 * Δ.f ^ n' * hv' n, by
        rw [Prod.snd_add, b, b']; simp only [map_add, map_mul, map_pow]
        linear_combination (-φ.χ true y * φ.x ^ n) * hx' n' - φ.χ true y' * φ.x ^ n' * hx' n⟩
      zero_mem' := ⟨0, 0, by simp, by simp⟩
      neg_mem' := fun ⟨n, y, a, b⟩ => ⟨n, -y, by simp [a], by simp [b]⟩ }
  have le : Δ.ring R false ≤ D.map (RingHom.fst L M) := gen_mono_of_span_le.2
    ⟨fun a h => ⟨(_, _), ⟨0, ⟨_, algebra_map_mem_gen_1 h⟩, rfl, rfl⟩, by simp⟩, by
      rintro _ ⟨i, rfl⟩
      refine ⟨(_, _), ⟨2, ⟨_, coordinate_mem_generated_field ⟨i, rfl⟩⟩, rfl, rfl⟩, ?_⟩
      change Δ.e i / (Δ.η * Δ.f ^ 2) * Δ.f ^ 2 = Δ.e i / Δ.η
      rw [← div_div, div_mul_cancel₀ _ (pow_ne_zero 2 pair_eq_code_of_equality)]⟩
  have mem : ∀ b (y : Δ.ring R b), (y.1, φ.χ b y) ∈ D := fun b y => by
    cases b
    · obtain ⟨z, ⟨n, y', a, -⟩, e⟩ := le y.2
      exact ⟨n, y', e.symm.trans a, φ.overlap y y' n (e.symm.trans a)⟩
    · exact ⟨0, y, by simp, by simp⟩
  refine ⟨D, fun b => ((Δ.ring R b).subtype.prod (φ.χ b)).codRestrict D (mem b), ?_, fun _ _ => rfl⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨z, n, y, a, b⟩ (h : z.1 = 0)
  have : y = 0 := Subtype.ext ((mul_eq_zero.1 (a.symm.trans h)).resolve_right (pow_ne_zero n pair_eq_code_of_equality))
  exact Subtype.ext (Prod.ext h (by simpa [this] using b))

theorem aeval_aeval_mem_subring (c : AnalyticLocalSection K L m) {s : Set L} (h : c.φ ∈ gen R s) (h' : c.z ∈ gen R s) (p : K[X][X])
    (hp : ∀ i j, (p.coeff i).coeff j ∈ R) : c.val p ∈ gen R s := by
  rw [AnalyticLocalSection.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem h' _)
  rw [Algebra.smul_def]
  exact mul_mem (algebra_map_mem_gen_1 (hp i j)) (pow_mem h _)

theorem exists_siegel_combination_matrix {d : Derivation K L L} {k : ℕ} (g : Δ.Num_100 R Q d k) (b : Bool) (r : Ideal (Δ.ring R b))
    (hr : r ≠ ⊤) : ∃ c ∈ Δ.exists_curve_derivation_bound b, ∃ h a : Δ.ring R b, h.1 = c.val c.h ∧ a.1 = c.alg_hom_eq_of_separable_pow Q ∧ h ∉ r ∧
      ∀ O : Subring L, Δ.ring R b ≤ O → h.1⁻¹ ∈ O → c.ring R ≤ O := by
  have hφ : ∀ c ∈ Δ.exists_curve_derivation_bound b, c.φ ∈ Δ.ring R b := fun c hc => (g.exists_chart_for_parameter_fiber b c hc).1 ▸ (g.mem b).2
  have hh : ∀ c ∈ Δ.exists_curve_derivation_bound b, c.val c.h ∈ Δ.ring R b := fun c hc =>
    aeval_aeval_mem_subring c (hφ c hc) (g.exists_chart_for_parameter_fiber b c hc).2.2.1 _ fun i j => ((g.exists_chart_for_parameter_fiber b c hc).2.1.coeff i j).2
  obtain ⟨β, hβ, e⟩ := g.cover b
  obtain ⟨c, hc⟩ : ∃ c : Δ.exists_curve_derivation_bound b, (⟨_, hh c c.2⟩ : Δ.ring R b) ∉ r := by
    by_contra! H
    refine hr ((Ideal.eq_top_iff_one r).2 ?_)
    have : (1 : Δ.ring R b) = ∑ c : Δ.exists_curve_derivation_bound b, ⟨β c, hβ c⟩ * ⟨_, hh c c.2⟩ := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_coe_sort]; rfl)
    rw [this]
    exact sum_mem fun c _ => r.mul_mem_left _ (H c)
  have ha : c.1.alg_hom_eq_of_separable_pow Q ∈ Δ.ring R b := by
    rw [AnalyticLocalSection.alg_hom_eq_of_separable_pow]
    rcases e : c.1.sum_abs_log_finite_places_le with _ | j
    · exact one_mem _
    · exact sub_mem (hφ c c.2) (algebra_map_mem_gen_1 (((g.exists_chart_for_parameter_fiber b c c.2).2.1.point j e).2.1 _ (.inl rfl)).2)
  refine ⟨c, c.2, _, ⟨_, ha⟩, rfl, rfl, hc, fun O h h' => gen_mono_of_span_le.2 ⟨fun a m => h (algebra_map_mem_gen_1 m), ?_⟩⟩
  rintro _ (rfl | rfl | rfl)
  exacts [h (hφ c c.2), h (g.exists_chart_for_parameter_fiber b c c.2).2.2.1, h']

end w_arith.UniformTestBounds.ExtensionValuation
