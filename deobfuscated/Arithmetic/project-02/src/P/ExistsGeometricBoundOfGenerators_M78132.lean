import P.UniformEndpointHypotheses_M64048
import P.ReducePrimePowMul_M69557

noncomputable section
namespace w_arith.UniformTestBounds.ValuationCenters
open has_bounded_polynomial_representation.V Polynomial
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → PadicComplexValuation K L} {d : Derivation K L L} {k : ℕ}
  {Δ : ApproximateRootTranslations K L m} {R : Subring K}

theorem window_unit_ne_zero (h : Δ.Num_100 R Q d k) (b : Bool) : Δ.u b ≠ 0 := by
  obtain ⟨β, -, hβ⟩ := h.cover b
  obtain ⟨c, hc, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hβ ▸ one_ne_zero)
  exact fun e => (h.exists_chart_for_parameter_fiber b c hc).2.2.2.2.1 (by rw [e, zero_div])

theorem matrix_image_mem {y : L} (hy : bounded_adjoin_representation R Δ.e y) (b : Bool) : y / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := hy
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (algebra_map_mem_gen_1 (ha i)) (coordinate_mem_generated_field ⟨i, rfl⟩)

theorem ring_le_of_generators_mem (h : Δ.Num_100 R Q d k) (W : ValuationSubring L) (hW : ∀ a ∈ R, algebraMap K L a ∈ W) :
    ∃ b, Δ.ring R b ≤ W.toSubring := by
  have : ∃ b, Δ.φ b ∈ W := (W.mem_or_inv_mem Δ.f).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨b, hb⟩ := this
  refine ⟨b, gen_mono_of_span_le.2 ⟨hW, ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  have le : gen R {Δ.φ b} ≤ W.toSubring := gen_mono_of_span_le.2 ⟨hW, Set.singleton_subset_iff.2 hb⟩
  have hi : IsIntegral W (Δ.e i / Δ.u b) :=
    (mem_integral_closure_adjoin_iff.1 (h.integral b i)).map_of_comp_eq (Subring.inclusion le) (RingHom.id L) rfl
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact show Δ.e i / Δ.u b ∈ W from hw ▸ w.2

theorem aeval_aeval_mem_subring (c : AnalyticLocalSection K L m) {C : Subring L} {p : K[X][Y]} (hp : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (h : c.φ ∈ C) (h' : c.z ∈ C) : c.val p ∈ C := by
  rw [AnalyticLocalSection.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem h' _)
  rw [Algebra.smul_def]
  exact mul_mem (hp i j) (pow_mem h _)

theorem section_value_mem_ring (h : Δ.Num_100 R Q d k) {b : Bool} {c : AnalyticLocalSection K L m} (hc : c ∈ Δ.exists_curve_derivation_bound b) : c.val c.h ∈ Δ.ring R b := by
  obtain ⟨h1, h2, h3, -⟩ := h.exists_chart_for_parameter_fiber b c hc
  exact aeval_aeval_mem_subring c (fun i j => algebra_map_mem_gen_1 (h2.coeff i j).2) (h1 ▸ (h.mem b).2) h3

theorem closure_insert_inverse_eq_ring (h : Δ.Num_100 R Q d k) {b : Bool} {c : AnalyticLocalSection K L m} (hc : c ∈ Δ.exists_curve_derivation_bound b) :
    Subring.closure (insert (c.val c.h)⁻¹ (Δ.ring R b : Set L)) = c.ring R := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.exists_chart_for_parameter_fiber b c hc
  apply le_antisymm
  · rw [Subring.closure_le, Set.insert_subset_iff]
    exact ⟨coordinate_mem_generated_field (by simp), gen_mono_of_span_le.2 ⟨fun a => algebra_map_mem_gen_1, Set.range_subset_iff.2 h4⟩⟩
  · refine gen_mono_of_span_le.2 ⟨fun a ha => Subring.subset_closure (.inr (algebra_map_mem_gen_1 ha)), ?_⟩
    rintro _ (rfl | rfl | rfl)
    · exact Subring.subset_closure (.inr (h1 ▸ (h.mem b).2))
    · exact Subring.subset_closure (.inr h3)
    · exact Subring.subset_closure (.inl rfl)

theorem indicator_transform_mono (h : Δ.Num_100 R Q d k) (W : ValuationSubring L) {b : Bool} (hW : Δ.ring R b ≤ W.toSubring) :
    ∃ c ∈ Δ.exists_curve_derivation_bound b, c.ring R ≤ W.toSubring := by
  obtain ⟨β, hb, hβ⟩ := h.cover b
  have : ∃ c ∈ Δ.exists_curve_derivation_bound b, 1 ≤ W.valuation (β c * c.val c.h) := by
    by_contra! H
    have := W.valuation.map_sum_lt one_ne_zero H
    simp [hβ] at this
  obtain ⟨c, hc, h1⟩ := this
  refine ⟨c, hc, ?_⟩
  rw [← closure_insert_inverse_eq_ring h hc, Subring.closure_le, Set.insert_subset_iff]
  refine ⟨(W.valuation_le_one_iff _).1 ?_, hW⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ (h1.trans ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hb c)))

variable (A : PolynomialReconstructionConditions Q d k)

def exists_geometric_bound_of_generators (x : Fin A.n × Σ j, Fin (A.Δ j).n ⊕ Bool) : L :=
  if x.2.1 ∈ A.J then algebraMap K L (A.ρ x.1 * A.r x.2.1) * x.2.2.elim (A.Δ x.2.1).e (A.Δ x.2.1).u else 0

theorem diagonal_generator_ne_zero_1 {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) : exists_geometric_bound_of_generators A (j, ⟨j, .inr b⟩) ≠ 0 := by
  simp [exists_geometric_bound_of_generators, hj, (A.ne j hj).1, (A.ne j hj).2, window_unit_ne_zero (A.good j hj) b]

theorem generator_inr_apply [CharZero K] {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) :
    hypersurface_of_finite_trdeg (exists_geometric_bound_of_generators A) (j, ⟨j, .inr b⟩) = (A.Δ j).ring (hypersurface_of_finite_trdeg A.ρ j) b := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have h1 := (map_ne_zero (algebraMap K L)).2 (A.ne j hj).1
  have h2 := (map_ne_zero (algebraMap K L)).2 (A.ne j hj).2
  have h3 := window_unit_ne_zero (A.good j hj) b
  apply le_antisymm
  · rw [hypersurface_of_finite_trdeg, Subring.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨⟨i, j', a⟩, rfl⟩)
    · rw [← map_ratCast (algebraMap K L)]
      exact algebra_map_mem_gen_1 (Subring.subset_closure (.inl ⟨q, rfl⟩))
    by_cases hj' : j' ∈ A.J
    swap
    · simp [exists_geometric_bound_of_generators, hj']
    obtain ⟨-, g1, g2⟩ := A.glue j hj j' hj'
    have g : bounded_adjoin_representation (hypersurface_of_finite_trdeg A.ρ j) (A.Δ j).e ((A.r j' / A.r j) • a.elim (A.Δ j').e (A.Δ j').u) := by
      cases a
      · exact g1 _
      · exact g2 _
    have hi : A.ρ i / A.ρ j ∈ hypersurface_of_finite_trdeg A.ρ j := Subring.subset_closure (.inr ⟨i, rfl⟩)
    have := mul_mem (algebra_map_mem_gen_1 hi) (matrix_image_mem g b)
    convert SetLike.mem_coe.2 this using 1
    simp only [exists_geometric_bound_of_generators, hj, hj', ite_true, map_mul, map_div₀, Algebra.smul_def, Sum.elim_inr]
    field_simp
  · refine gen_mono_of_span_le.2 ⟨?_, ?_⟩
    · change hypersurface_of_finite_trdeg A.ρ j ≤ Subring.comap (algebraMap K L) (hypersurface_of_finite_trdeg (exists_geometric_bound_of_generators A) (j, ⟨j, .inr b⟩))
      rw [hypersurface_of_finite_trdeg, Subring.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
      · exact Subring.subset_closure (.inl ⟨q, (map_ratCast _ _).symm⟩)
      · refine Subring.subset_closure (.inr ⟨(i, ⟨j, .inr b⟩), ?_⟩)
        simp only [exists_geometric_bound_of_generators, hj, ite_true, map_mul, map_div₀, Sum.elim_inr]
        field_simp
    · rintro _ ⟨i, rfl⟩
      refine Subring.subset_closure (.inr ⟨(j, ⟨j, .inl i⟩), ?_⟩)
      simp only [exists_geometric_bound_of_generators, hj, ite_true, map_mul, Sum.elim_inr, Sum.elim_inl]
      field_simp

end w_arith.UniformTestBounds.ValuationCenters
